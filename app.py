from __future__ import annotations

import base64
import json
import mimetypes
import os
import queue
import re
import ssl
import tempfile
import threading
import uuid
import xml.etree.ElementTree as ET
import zipfile
from dataclasses import asdict, dataclass
from datetime import datetime
from http.client import HTTPConnection, HTTPSConnection, HTTPResponse
from pathlib import Path
from tkinter import BooleanVar, StringVar, Tk, filedialog, messagebox
from tkinter import ttk
from urllib.parse import quote, unquote, urlparse


APP_TITLE = "WebDAV 全量备份工具"
APPDATA_DIR = Path(os.environ.get("APPDATA") or (Path.home() / "AppData" / "Roaming")) / "WebDAV-Full-Backup"
SETTINGS_PATH = APPDATA_DIR / "settings.json"
RUNTIME_DIR = Path(__file__).with_name("runtime_cache")
LOG_POLL_INTERVAL_MS = 200


class WebDAVError(Exception):
    """WebDAV 操作异常。"""


@dataclass
class BackupTask:
    task_id: str
    name: str
    source_path: str
    webdav_url: str
    username: str
    password: str
    remote_dir: str
    enabled: bool = True
    keep_latest_only: bool = False

    @classmethod
    def from_dict(cls, data: dict) -> "BackupTask":
        return cls(
            task_id=str(data.get("task_id") or uuid.uuid4()),
            name=str(data.get("name") or "").strip(),
            source_path=str(data.get("source_path") or "").strip(),
            webdav_url=str(data.get("webdav_url") or "").strip(),
            username=str(data.get("username") or "").strip(),
            password=str(data.get("password") or ""),
            remote_dir=str(data.get("remote_dir") or "").strip(),
            enabled=bool(data.get("enabled", True)),
            keep_latest_only=bool(data.get("keep_latest_only", False)),
        )


@dataclass
class WebDAVDefaults:
    webdav_url: str = ""
    username: str = ""
    password: str = ""
    remote_dir: str = ""

    @classmethod
    def from_dict(cls, data: dict) -> "WebDAVDefaults":
        return cls(
            webdav_url=str(data.get("webdav_url") or "").strip(),
            username=str(data.get("username") or "").strip(),
            password=str(data.get("password") or ""),
            remote_dir=str(data.get("remote_dir") or "").strip(),
        )


@dataclass
class AppSettings:
    tasks: list[BackupTask]
    webdav_defaults: WebDAVDefaults

    @classmethod
    def empty(cls) -> "AppSettings":
        return cls(tasks=[], webdav_defaults=WebDAVDefaults())

    @classmethod
    def from_dict(cls, data: dict) -> "AppSettings":
        raw_tasks = data.get("tasks", [])
        raw_defaults = data.get("webdav_defaults", {})

        if not isinstance(raw_tasks, list):
            raise ValueError("设置文件格式错误，tasks 必须是数组。")
        if not isinstance(raw_defaults, dict):
            raise ValueError("设置文件格式错误，webdav_defaults 必须是对象。")

        return cls(
            tasks=[BackupTask.from_dict(item) for item in raw_tasks if isinstance(item, dict)],
            webdav_defaults=WebDAVDefaults.from_dict(raw_defaults),
        )


def load_app_settings() -> AppSettings:
    if not SETTINGS_PATH.exists():
        return AppSettings.empty()

    try:
        content = json.loads(SETTINGS_PATH.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError) as exc:
        raise ValueError(f"设置文件读取失败：{exc}") from exc

    if not isinstance(content, dict):
        raise ValueError("设置文件格式错误，根节点必须是对象。")

    return AppSettings.from_dict(content)


def save_app_settings(settings: AppSettings) -> None:
    APPDATA_DIR.mkdir(parents=True, exist_ok=True)
    tmp_path = SETTINGS_PATH.with_suffix(".tmp")
    tmp_path.write_text(
        json.dumps(
            {
                "tasks": [asdict(task) for task in settings.tasks],
                "webdav_defaults": asdict(settings.webdav_defaults),
            },
            ensure_ascii=False,
            indent=2,
        ),
        encoding="utf-8",
    )
    tmp_path.replace(SETTINGS_PATH)


def sanitize_file_name(name: str) -> str:
    cleaned = "".join(ch for ch in name if ch not in '<>:"/\\|?*').strip()
    return cleaned or "backup"


def normalize_remote_dir(remote_dir: str) -> str:
    stripped = remote_dir.strip().replace("\\", "/")
    parts: list[str] = []

    for segment in stripped.split("/"):
        segment = segment.strip()
        if not segment:
            continue
        if segment in {".", ".."}:
            raise ValueError("远端目录不能包含 . 或 ..")
        parts.append(segment)

    return "/".join(parts)


def validate_task(task: BackupTask) -> None:
    if not task.name:
        raise ValueError("任务名称不能为空。")
    if not task.source_path:
        raise ValueError("源路径不能为空。")
    source = Path(task.source_path)
    if not source.exists():
        raise ValueError("源路径不存在。")
    if source.is_symlink():
        raise ValueError("源路径不能是符号链接。")
    if not source.is_file() and not source.is_dir():
        raise ValueError("源路径必须是普通文件或目录。")
    if not task.webdav_url:
        raise ValueError("WebDAV 地址不能为空。")

    parsed = urlparse(task.webdav_url)
    if parsed.scheme not in {"http", "https"}:
        raise ValueError("WebDAV 地址必须以 http:// 或 https:// 开头。")
    if not parsed.netloc:
        raise ValueError("WebDAV 地址缺少主机名。")
    if parsed.params or parsed.query or parsed.fragment:
        raise ValueError("WebDAV 地址不能包含参数或片段。")

    normalize_remote_dir(task.remote_dir)


def build_remote_target(task: BackupTask, timestamp: datetime) -> tuple[str, str]:
    safe_task_name = sanitize_file_name(task.name)
    base_remote_dir = normalize_remote_dir(task.remote_dir)
    remote_dir = "/".join(part for part in [base_remote_dir, safe_task_name] if part)
    remote_name = f"{safe_task_name}-{timestamp.strftime('%Y-%m-%d-%H%M%S')}.zip"
    return remote_dir, remote_name


def create_archive(task: BackupTask, work_dir: Path, archive_name: str) -> Path:
    source = Path(task.source_path)
    archive_path = work_dir / archive_name

    with zipfile.ZipFile(
        archive_path,
        mode="w",
        compression=zipfile.ZIP_DEFLATED,
        compresslevel=6,
    ) as zip_file:
        if source.is_file():
            zip_file.write(source, arcname=source.name)
        else:
            root_name = sanitize_file_name(source.name or task.name)
            wrote_anything = False

            for current_root, dir_names, file_names in os.walk(source, followlinks=False):
                current_path = Path(current_root)
                relative_root = current_path.relative_to(source)
                archive_root = Path(root_name) / relative_root if relative_root.parts else Path(root_name)

                if current_path.is_symlink():
                    dir_names[:] = []
                    continue

                safe_dir_names: list[str] = []
                for dir_name in list(dir_names):
                    dir_path = current_path / dir_name
                    if dir_path.is_symlink():
                        continue
                    safe_dir_names.append(dir_name)
                dir_names[:] = safe_dir_names

                if not dir_names and not file_names:
                    info = zipfile.ZipInfo(str(archive_root).replace("\\", "/") + "/")
                    zip_file.writestr(info, "")
                    wrote_anything = True

                for file_name in file_names:
                    file_path = current_path / file_name
                    if file_path.is_symlink():
                        continue
                    arcname = (archive_root / file_name).as_posix()
                    zip_file.write(file_path, arcname=arcname)
                    wrote_anything = True

            if not wrote_anything:
                info = zipfile.ZipInfo(f"{root_name}/")
                zip_file.writestr(info, "")

    return archive_path


class WebDAVClient:
    def __init__(self, base_url: str, username: str, password: str) -> None:
        parsed = urlparse(base_url.rstrip("/"))
        self.scheme = parsed.scheme
        self.host = parsed.hostname
        self.port = parsed.port
        self.base_path = parsed.path.rstrip("/")
        self.username = username
        self.password = password

        if not self.host:
            raise ValueError("WebDAV 地址缺少主机名。")

        if self.scheme == "https":
            self._ssl_context = ssl.create_default_context()
        else:
            self._ssl_context = None

    def _connect(self) -> HTTPConnection:
        if self.scheme == "https":
            return HTTPSConnection(self.host, self.port, context=self._ssl_context, timeout=120)
        return HTTPConnection(self.host, self.port, timeout=120)

    def _authorization_header(self) -> str:
        token = base64.b64encode(f"{self.username}:{self.password}".encode("utf-8")).decode("ascii")
        return f"Basic {token}"

    def _build_remote_path(self, *segments: str) -> str:
        path_segments: list[str] = []
        for segment in segments:
            if not segment:
                continue
            for part in segment.split("/"):
                part = part.strip()
                if part:
                    path_segments.append(part)
        encoded_segments = [quote(segment, safe="") for segment in path_segments]

        parts: list[str] = []
        if self.base_path:
            parts.append(self.base_path.lstrip("/"))
        parts.extend(encoded_segments)
        return "/" + "/".join(parts)

    def _request(
        self,
        method: str,
        remote_path: str,
        body=None,
        headers: dict[str, str] | None = None,
    ) -> tuple[int, bytes]:
        request_headers = {"Authorization": self._authorization_header()}
        if headers:
            request_headers.update(headers)

        connection = self._connect()
        try:
            connection.request(method, remote_path, body=body, headers=request_headers)
            response: HTTPResponse = connection.getresponse()
            payload = response.read()
            return response.status, payload
        finally:
            connection.close()

    def ensure_directory(self, remote_dir: str) -> None:
        normalized = normalize_remote_dir(remote_dir)
        segments = normalized.split("/") if normalized else []
        current_segments: list[str] = []

        for segment in segments:
            current_segments.append(segment)
            remote_path = self._build_remote_path(*current_segments)
            status, payload = self._request("MKCOL", remote_path)
            if status in {200, 201, 204, 301, 302, 405}:
                continue
            message = payload.decode("utf-8", errors="ignore") or "远端目录创建失败"
            raise WebDAVError(f"创建远端目录失败（{status}）：{message}")

    def upload_file(self, local_path: Path, remote_dir: str, remote_name: str) -> None:
        normalized = normalize_remote_dir(remote_dir)
        if normalized:
            self.ensure_directory(normalized)

        remote_path = self._build_remote_path(normalized, remote_name)
        content_type = mimetypes.guess_type(local_path.name)[0] or "application/octet-stream"
        file_size = local_path.stat().st_size

        connection = self._connect()
        try:
            connection.putrequest("PUT", remote_path)
            connection.putheader("Authorization", self._authorization_header())
            connection.putheader("Content-Type", content_type)
            connection.putheader("Content-Length", str(file_size))
            connection.endheaders()

            with local_path.open("rb") as file_handle:
                while True:
                    chunk = file_handle.read(1024 * 1024)
                    if not chunk:
                        break
                    connection.send(chunk)

            response = connection.getresponse()
            payload = response.read()
            if response.status not in {200, 201, 204}:
                message = payload.decode("utf-8", errors="ignore") or "上传失败"
                raise WebDAVError(f"上传失败（{response.status}）：{message}")
        finally:
            connection.close()

    def list_files(self, remote_dir: str) -> list[tuple[str, str]]:
        """返回远端目录下的文件列表，元素为 (文件名, 远端路径)。"""
        normalized = normalize_remote_dir(remote_dir)
        remote_path = self._build_remote_path(normalized)
        if not remote_path.endswith("/"):
            remote_path += "/"

        body = (
            '<?xml version="1.0" encoding="utf-8"?>'
            '<d:propfind xmlns:d="DAV:"><d:prop><d:resourcetype/></d:prop></d:propfind>'
        ).encode("utf-8")
        status, payload = self._request(
            "PROPFIND",
            remote_path,
            body=body,
            headers={"Depth": "1", "Content-Type": "application/xml; charset=utf-8"},
        )
        if status not in {200, 207}:
            message = payload.decode("utf-8", errors="ignore") or "读取远端目录失败"
            raise WebDAVError(f"读取远端目录失败（{status}）：{message}")

        try:
            tree = ET.fromstring(payload)
        except ET.ParseError as exc:
            raise WebDAVError(f"远端目录列表解析失败：{exc}") from exc

        files: list[tuple[str, str]] = []
        for response in tree.iter("{DAV:}response"):
            href_node = response.find("{DAV:}href")
            if href_node is None or not href_node.text:
                continue
            href = href_node.text.strip()
            href_path = urlparse(href).path or href
            if href_path.endswith("/"):
                continue

            resource_type = response.find("{DAV:}propstat/{DAV:}prop/{DAV:}resourcetype")
            if resource_type is not None and resource_type.find("{DAV:}collection") is not None:
                continue

            name = unquote(href_path.rstrip("/").rsplit("/", 1)[-1])
            if name:
                files.append((name, href_path))
        return files

    def delete_file(self, remote_path: str) -> None:
        status, payload = self._request("DELETE", remote_path)
        if status not in {200, 202, 204, 404}:
            message = payload.decode("utf-8", errors="ignore") or "删除失败"
            raise WebDAVError(f"删除失败（{status}）：{message}")

    def delete_old_archives(self, remote_dir: str, archive_base: str, keep_name: str) -> list[str]:
        """删除该任务目录下除 keep_name 以外的历史备份，返回被删除的文件名。"""
        pattern = re.compile(rf"^{re.escape(archive_base)}-\d{{4}}-\d{{2}}-\d{{2}}-\d{{6}}\.zip$")
        deleted: list[str] = []
        for name, remote_path in self.list_files(remote_dir):
            if name == keep_name or not pattern.match(name):
                continue
            self.delete_file(remote_path)
            deleted.append(name)
        return deleted


class BackupApp:
    def __init__(self, root: Tk) -> None:
        self.root = root
        self.root.title(APP_TITLE)
        self.root.geometry("1400x780")
        self.root.minsize(1080, 680)

        self.tasks: list[BackupTask] = []
        self.status_map: dict[str, str] = {}
        self.active_tasks: set[str] = set()
        self.event_queue: queue.Queue[tuple[str, tuple[str, ...]]] = queue.Queue()
        self.editing_task_id: str | None = None
        self.webdav_defaults = WebDAVDefaults()
        self.app_settings = AppSettings.empty()

        self.name_var = StringVar()
        self.source_path_var = StringVar()
        self.webdav_url_var = StringVar()
        self.username_var = StringVar()
        self.password_var = StringVar()
        self.remote_dir_var = StringVar()
        self.enabled_var = BooleanVar(value=True)
        self.keep_latest_only_var = BooleanVar(value=False)
        self.footer_var = StringVar(value="准备就绪")

        self._build_ui()
        self._load_initial_tasks()
        self._refresh_task_tree()
        self.root.after(100, self._set_initial_pane_ratio)
        self._poll_events()

    def _set_initial_pane_ratio(self) -> None:
        total_width = self.content_pane.winfo_width()
        if total_width <= 1:
            self.root.after(100, self._set_initial_pane_ratio)
            return

        self.content_pane.sashpos(0, int(total_width * 0.75))

    def _build_ui(self) -> None:
        style = ttk.Style()
        try:
            style.theme_use("vista")
        except Exception:
            pass

        main_frame = ttk.Frame(self.root, padding=12)
        main_frame.pack(fill="both", expand=True)

        header = ttk.Label(
            main_frame,
            text=APP_TITLE,
            font=("Microsoft YaHei UI", 18, "bold"),
        )
        header.pack(anchor="w")

        subtitle = ttk.Label(
            main_frame,
            text="支持多个任务，手动触发全量压缩备份，并按日期上传到 WebDAV。",
        )
        subtitle.pack(anchor="w", pady=(4, 10))

        self.content_pane = ttk.Panedwindow(main_frame, orient="horizontal")
        self.content_pane.pack(fill="both", expand=True)

        left_panel = ttk.Frame(self.content_pane, padding=(0, 0, 12, 0))
        right_panel = ttk.Frame(self.content_pane)
        self.content_pane.add(left_panel, weight=3)
        self.content_pane.add(right_panel, weight=1)

        self.task_tree = ttk.Treeview(
            left_panel,
            columns=("name", "source", "remote", "status"),
            show="headings",
            height=14,
        )
        self.task_tree.heading("name", text="任务名称")
        self.task_tree.heading("source", text="源路径")
        self.task_tree.heading("remote", text="远端目录")
        self.task_tree.heading("status", text="状态")
        self.task_tree.column("name", width=180, anchor="w")
        self.task_tree.column("source", width=460, anchor="w")
        self.task_tree.column("remote", width=240, anchor="w")
        self.task_tree.column("status", width=100, anchor="center")
        self.task_tree.pack(fill="both", expand=True)
        self.task_tree.bind("<<TreeviewSelect>>", self._on_task_selected)

        list_actions = ttk.Frame(left_panel)
        list_actions.pack(fill="x", pady=(10, 0))

        ttk.Button(list_actions, text="新建任务", command=self._clear_form).pack(side="left")
        ttk.Button(list_actions, text="保存任务", command=self._save_task_from_form).pack(side="left", padx=8)
        ttk.Button(list_actions, text="删除任务", command=self._delete_selected_task).pack(side="left")
        ttk.Button(list_actions, text="立即备份", command=self._run_selected_backup).pack(side="right")
        ttk.Button(list_actions, text="备份全部", command=self._run_all_backups).pack(side="right", padx=(0, 8))

        form_title = ttk.Label(right_panel, text="任务配置")
        form_title.pack(anchor="w", pady=(0, 8))

        form_card = ttk.Frame(right_panel, padding=12)
        form_card.pack(fill="x")

        self._create_form_row(form_card, "任务名称", self.name_var, 0)
        self._create_source_row(form_card, 1)
        self._create_form_row(form_card, "WebDAV 地址", self.webdav_url_var, 2)
        self._create_form_row(form_card, "用户名", self.username_var, 3)
        self._create_form_row(form_card, "密码", self.password_var, 4, show="*")
        self._create_form_row(form_card, "远端目录", self.remote_dir_var, 5)

        enabled_check = ttk.Checkbutton(
            form_card,
            text="启用该任务（参与“备份全部”）",
            variable=self.enabled_var,
        )
        enabled_check.grid(row=6, column=1, sticky="w", pady=(6, 0))

        keep_latest_check = ttk.Checkbutton(
            form_card,
            text="只保留最新一份（本次备份成功后再删除旧版本）",
            variable=self.keep_latest_only_var,
        )
        keep_latest_check.grid(row=7, column=1, sticky="w", pady=(6, 0))

        footer = ttk.Label(main_frame, textvariable=self.footer_var)
        footer.pack(fill="x", pady=(8, 0))

    def _create_form_row(
        self,
        parent,
        label_text: str,
        variable: StringVar,
        row: int,
        show: str | None = None,
    ) -> None:
        ttk.Label(parent, text=label_text).grid(row=row, column=0, sticky="w", pady=6, padx=(0, 12))
        entry = ttk.Entry(parent, textvariable=variable, show=show)
        entry.grid(row=row, column=1, sticky="ew", pady=6)
        parent.columnconfigure(1, weight=1)

    def _create_source_row(self, parent, row: int) -> None:
        ttk.Label(parent, text="源路径").grid(row=row, column=0, sticky="w", pady=6, padx=(0, 12))
        source_frame = ttk.Frame(parent)
        source_frame.grid(row=row, column=1, sticky="ew", pady=6)
        source_frame.columnconfigure(0, weight=1)
        button_frame = ttk.Frame(source_frame)
        button_frame.grid(row=1, column=0, sticky="w", pady=(8, 0))

        ttk.Entry(source_frame, textvariable=self.source_path_var).grid(row=0, column=0, sticky="ew")
        ttk.Button(button_frame, text="选择文件", command=self._pick_file).pack(side="left")
        ttk.Button(button_frame, text="选择目录", command=self._pick_directory).pack(side="left", padx=(8, 0))
        parent.columnconfigure(1, weight=1)

    def _load_initial_tasks(self) -> None:
        try:
            self.app_settings = load_app_settings()
        except ValueError as exc:
            messagebox.showerror("配置错误", str(exc))
            self.app_settings = AppSettings.empty()

        self.tasks = self.app_settings.tasks
        self.webdav_defaults = self.app_settings.webdav_defaults

        for task in self.tasks:
            self.status_map[task.task_id] = "待命"

        self._apply_webdav_defaults()

    def _refresh_task_tree(self) -> None:
        selected = self.task_tree.selection()
        selected_task_id = selected[0] if selected else self.editing_task_id

        for item_id in self.task_tree.get_children():
            self.task_tree.delete(item_id)

        for task in self.tasks:
            status = self.status_map.get(task.task_id, "待命")
            display_name = task.name if task.enabled else f"{task.name}（已禁用）"
            self.task_tree.insert(
                "",
                "end",
                iid=task.task_id,
                values=(display_name, task.source_path, task.remote_dir or "/", status),
            )

        if selected_task_id and self.task_tree.exists(selected_task_id):
            self.task_tree.selection_set(selected_task_id)

    def _on_task_selected(self, _event=None) -> None:
        selection = self.task_tree.selection()
        if not selection:
            return

        task_id = selection[0]
        task = self._find_task(task_id)
        if task is None:
            return

        self.editing_task_id = task.task_id
        self.name_var.set(task.name)
        self.source_path_var.set(task.source_path)
        self.webdav_url_var.set(task.webdav_url)
        self.username_var.set(task.username)
        self.password_var.set(task.password)
        self.remote_dir_var.set(task.remote_dir)
        self.enabled_var.set(task.enabled)
        self.keep_latest_only_var.set(task.keep_latest_only)
        self.footer_var.set(f"正在编辑任务：{task.name}")

    def _find_task(self, task_id: str) -> BackupTask | None:
        for task in self.tasks:
            if task.task_id == task_id:
                return task
        return None

    def _pick_file(self) -> None:
        file_path = filedialog.askopenfilename(title="选择要备份的文件")
        if file_path:
            self.source_path_var.set(file_path)

    def _pick_directory(self) -> None:
        dir_path = filedialog.askdirectory(title="选择要备份的目录")
        if dir_path:
            self.source_path_var.set(dir_path)

    def _clear_form(self) -> None:
        self.editing_task_id = None
        self.name_var.set("")
        self.source_path_var.set("")
        self._apply_webdav_defaults()
        self.enabled_var.set(True)
        self.keep_latest_only_var.set(False)
        self.task_tree.selection_remove(self.task_tree.selection())
        self.footer_var.set("已切换到新建任务")

    def _apply_webdav_defaults(self) -> None:
        self.webdav_url_var.set(self.webdav_defaults.webdav_url)
        self.username_var.set(self.webdav_defaults.username)
        self.password_var.set(self.webdav_defaults.password)
        self.remote_dir_var.set(self.webdav_defaults.remote_dir)

    def _read_form_task(self) -> BackupTask:
        task = BackupTask(
            task_id=self.editing_task_id or str(uuid.uuid4()),
            name=self.name_var.get().strip(),
            source_path=self.source_path_var.get().strip(),
            webdav_url=self.webdav_url_var.get().strip(),
            username=self.username_var.get().strip(),
            password=self.password_var.get(),
            remote_dir=self.remote_dir_var.get().strip(),
            enabled=self.enabled_var.get(),
            keep_latest_only=self.keep_latest_only_var.get(),
        )
        validate_task(task)
        task.remote_dir = normalize_remote_dir(task.remote_dir)
        return task

    def _save_task_from_form(self) -> None:
        try:
            task = self._read_form_task()
        except ValueError as exc:
            messagebox.showerror("表单校验失败", str(exc))
            return

        for index, current_task in enumerate(self.tasks):
            if current_task.task_id == task.task_id:
                self.tasks[index] = task
                break
        else:
            self.tasks.append(task)
            self.status_map[task.task_id] = "待命"

        self.webdav_defaults = WebDAVDefaults(
            webdav_url=task.webdav_url,
            username=task.username,
            password=task.password,
            remote_dir=task.remote_dir,
        )

        try:
            self.app_settings = AppSettings(
                tasks=self.tasks,
                webdav_defaults=self.webdav_defaults,
            )
            save_app_settings(self.app_settings)
        except OSError as exc:
            messagebox.showerror("保存失败", f"写入设置文件失败：{exc}")
            return

        self.editing_task_id = task.task_id
        self.footer_var.set(f"任务已保存：{task.name}")
        self._refresh_task_tree()

    def _delete_selected_task(self) -> None:
        selection = self.task_tree.selection()
        if not selection:
            messagebox.showwarning("无法删除", "请先选择一个任务。")
            return

        task = self._find_task(selection[0])
        if task is None:
            return

        confirmed = messagebox.askyesno("确认删除", f"确定要删除任务“{task.name}”吗？")
        if not confirmed:
            return

        self.tasks = [item for item in self.tasks if item.task_id != task.task_id]
        self.status_map.pop(task.task_id, None)

        try:
            self.app_settings = AppSettings(
                tasks=self.tasks,
                webdav_defaults=self.webdav_defaults,
            )
            save_app_settings(self.app_settings)
        except OSError as exc:
            messagebox.showerror("删除失败", f"写入设置文件失败：{exc}")
            return

        self._clear_form()
        self.footer_var.set(f"已删除任务：{task.name}")
        self._refresh_task_tree()

    def _run_selected_backup(self) -> None:
        selection = self.task_tree.selection()
        if not selection:
            messagebox.showwarning("无法备份", "请先选择一个任务。")
            return

        task = self._find_task(selection[0])
        if task is None:
            return

        self._start_backup(task)

    def _run_all_backups(self) -> None:
        enabled_tasks = [task for task in self.tasks if task.enabled]
        if not enabled_tasks:
            messagebox.showwarning("无法备份", "没有可执行的启用任务。")
            return

        for task in enabled_tasks:
            self._start_backup(task)

    def _start_backup(self, task: BackupTask) -> None:
        if task.task_id in self.active_tasks:
            self.footer_var.set(f"任务已在执行中：{task.name}")
            return

        try:
            validate_task(task)
        except ValueError as exc:
            messagebox.showerror("任务无效", f"{task.name}：{exc}")
            return

        self.active_tasks.add(task.task_id)
        self.status_map[task.task_id] = "执行中"
        self._refresh_task_tree()
        self.footer_var.set(f"开始备份：{task.name}")

        thread = threading.Thread(target=self._backup_worker, args=(task,), daemon=True)
        thread.start()

    def _backup_worker(self, task: BackupTask) -> None:
        try:
            timestamp = datetime.now()
            remote_dir, remote_name = build_remote_target(task, timestamp)
            self.event_queue.put(("progress", (task.task_id, f"{task.name}：正在打包",)))
            RUNTIME_DIR.mkdir(exist_ok=True)
            with tempfile.TemporaryDirectory(prefix="webdav_backup_", dir=RUNTIME_DIR) as temp_dir:
                temp_path = Path(temp_dir)
                archive_path = create_archive(task, temp_path, remote_name)

                self.event_queue.put(("progress", (task.task_id, f"{task.name}：正在上传",)))
                client = WebDAVClient(task.webdav_url, task.username, task.password)
                client.upload_file(archive_path, remote_dir, archive_path.name)

                cleanup_note = ""
                if task.keep_latest_only:
                    self.event_queue.put(("progress", (task.task_id, f"{task.name}：正在清理旧版本",)))
                    try:
                        deleted = client.delete_old_archives(
                            remote_dir,
                            sanitize_file_name(task.name),
                            archive_path.name,
                        )
                        cleanup_note = f"，已删除 {len(deleted)} 个旧版本"
                    except WebDAVError as exc:
                        cleanup_note = f"，但旧版本清理失败：{exc}"

            self.event_queue.put(("status", (task.task_id, "成功", f"备份完成：{task.name}{cleanup_note}")))
        except Exception as exc:
            self.event_queue.put(("status", (task.task_id, "失败", f"备份失败：{task.name}，{exc}")))
        finally:
            self.event_queue.put(("release", (task.task_id,)))

    def _poll_events(self) -> None:
        try:
            while True:
                event_type, payload = self.event_queue.get_nowait()
                if event_type == "progress":
                    task_id, footer = payload
                    if task_id in self.status_map and self.status_map[task_id] == "执行中":
                        self.footer_var.set(footer)
                elif event_type == "status":
                    task_id, status, footer = payload
                    self.status_map[task_id] = status
                    self.footer_var.set(footer)
                    self._refresh_task_tree()
                elif event_type == "release":
                    (task_id,) = payload
                    self.active_tasks.discard(task_id)
        except queue.Empty:
            pass

        self.root.after(LOG_POLL_INTERVAL_MS, self._poll_events)


def main() -> None:
    root = Tk()
    BackupApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
