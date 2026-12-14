#!/usr/bin/env python3
"""
SideKit - local server + GUI for installing .ipa files on your own iOS
device without the App Store.

Everything here uses only the Python standard library for the server/GUI
layer itself, so it can run before any extra dependency is installed. It
shells out to two well-known open-source tools for the actual work:

  - ipatool         (github.com/majd/ipatool)      Apple ID login + App
                                                     Store search/download.
  - pymobiledevice3  (pypi.org/project/pymobiledevice3)  talks to the
                                                     device over USB.
  - zsign            (github.com/zhlynn/zsign)      re-signs .ipa files
                                                     that did NOT come from
                                                     the App Store.

On first run, SideKit offers to fetch/install whatever is missing by
itself (no Terminal needed): pymobiledevice3 via pip, ipatool/zsign as
prebuilt binaries from their GitHub releases.
"""

# Must come before anything else: makes `str | None`-style type hints safe
# to parse on the older Python 3.9 that Apple still ships with the Command
# Line Tools on many Macs (without this, the whole file fails to even
# import there, which is exactly why the app was closing instantly).
from __future__ import annotations

import ctypes
import difflib
import hashlib
import json
import locale
import os
import platform
import re
import shutil
import signal
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import traceback
import urllib.error
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

def _resources_dir() -> Path:
    """Папка программы: там лежат ipatool, zsign, значок и родное окно.
    Обновлённый движок работает из отдельной папки обновлений, и искать
    соседей рядом с собой ему нельзя - их там нет. Настоящий адрес приходит
    в переменной SIDEKIT_HOME, а если её нет - берём привычные места."""
    told = os.environ.get("SIDEKIT_HOME")
    if told and Path(told).is_dir():
        return Path(told)
    here = Path(__file__).resolve().parent
    if (here / "bin").is_dir():
        return here                  # настоящая папка программы - с ipatool внутри
    for known in (Path("/Applications/SideKit.app/Contents/Resources"),
                  Path(os.environ.get("LOCALAPPDATA", "")) / "SideKit"):
        if (known / "bin").is_dir() or (known / "index.html").exists():
            return known
    return here


RESOURCES_DIR = _resources_dir()
BIN_DIR = RESOURCES_DIR / "bin"
DOWNLOADS_DIR = Path.home() / "Downloads" / "SideKit"
INDEX_HTML = RESOURCES_DIR / "index.html"
USER_AGENT = "SideKit-app (+https://github.com)"
# Windows has no ~/Library; every platform difference below hangs off these
# two flags rather than scattering checks through the code.
IS_MAC = sys.platform == "darwin"
IS_WINDOWS = os.name == "nt"

LOCK_DIR = (Path(os.environ.get("APPDATA", Path.home())) / "SideKit" if IS_WINDOWS
            else Path.home() / "Library" / "Application Support" / "SideKit")

# Every external tool SideKit runs (ipatool, pymobiledevice3) is a console
# program. On Windows that means a black window for each call - a flicker for
# short ones, a window that sits there for the whole length of a download.
# This flag starts them with no console attached at all.
NO_CONSOLE = {"creationflags": subprocess.CREATE_NO_WINDOW} if IS_WINDOWS else {}

# pythonw.exe (которым запускается программа на Windows, чтобы не было консоли)
# не имеет stdout - подпроцессы через него возвращают пустоту, и сбор App Store
# ID молча не работал. Для дочерних процессов нужен обычный python.exe.
PYTHON_EXE = sys.executable
if IS_WINDOWS and PYTHON_EXE.lower().endswith("pythonw.exe"):
    _console_python = Path(PYTHON_EXE).with_name("python.exe")
    if _console_python.exists():
        PYTHON_EXE = str(_console_python)

# А сама программа должна запускаться БЕЗ консольного окна. Это разные вещи:
# дочерним процессам нужен python.exe (у pythonw нет вывода), а самому SideKit
# нужен pythonw.exe - иначе при перезапуске на обновлении вылезает чёрное окно
# с текстом, которого раньше не было.
GUI_PYTHON_EXE = sys.executable
if IS_WINDOWS and GUI_PYTHON_EXE.lower().endswith("python.exe"):
    _windowless_python = Path(GUI_PYTHON_EXE).with_name("pythonw.exe")
    if _windowless_python.exists():
        GUI_PYTHON_EXE = str(_windowless_python)
LOCK_FILE = LOCK_DIR / "server.lock"

# Bump this any time server.py changes in a way that matters. It's how a
# new launch knows an already-running background server is stale (from an
# older download) rather than a legitimate already-running copy of itself,
# so it doesn't keep re-attaching to old, already-fixed-elsewhere code
# forever. Closing the browser tab does NOT stop the Python process behind
# it, so without this check a months-old process could quietly keep
# serving every future double-click of a newly downloaded SideKit.app.
SERVER_VERSION = "2026-12-14.152-ru-storefront"


# ---------------------------------------------------------------------------
# single-instance guard - if SideKit gets opened twice (e.g. double-clicked
# again while it's already running), the second launch should just open a
# browser tab pointing at the FIRST instance instead of starting a second
# server. Two servers each trying to `pip install` at the same time is
# exactly what makes setup look like it's hanging forever (pip serializes
# on a lock file, so the second install just waits on the first one).
# ---------------------------------------------------------------------------

def find_existing_instance_url() -> str | None:
    try:
        if not LOCK_FILE.exists():
            return None
        data = json.loads(LOCK_FILE.read_text(encoding="utf-8"))
        port = data.get("port")
        if not port or data.get("version") != SERVER_VERSION:
            return None
        req = urllib.request.Request(f"http://127.0.0.1:{port}/api/status")
        with urllib.request.urlopen(req, timeout=1.5) as r:
            if r.status == 200:
                return f"http://127.0.0.1:{port}/"
    except Exception:
        pass
    return None


def shut_down_stale_instance() -> None:
    """Best-effort: if an older-version SideKit server is still running in
    the background, ask it to exit so it stops serving stale code and
    doesn't sit around contending for pip/download locks."""
    try:
        if not LOCK_FILE.exists():
            return
        data = json.loads(LOCK_FILE.read_text(encoding="utf-8"))
        port = data.get("port")
        if not port:
            return
        req = urllib.request.Request(f"http://127.0.0.1:{port}/api/shutdown", method="POST")
        urllib.request.urlopen(req, timeout=1.5)
    except Exception:
        pass


def write_lock(port: int) -> None:
    try:
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        LOCK_FILE.write_text(json.dumps({"port": port, "pid": os.getpid(), "version": SERVER_VERSION}), encoding="utf-8")
    except Exception:
        pass


def remove_lock() -> None:
    """Deletes the lock only if it still describes THIS process. An older
    instance shutting down a moment after a newer one has started would
    otherwise erase the newcomer's entry, leaving a running server that
    nothing can find - so the next launch starts a second one alongside it."""
    try:
        data = json.loads(LOCK_FILE.read_text(encoding="utf-8"))
        if data.get("pid") != os.getpid():
            return
    except Exception:
        return
    try:
        LOCK_FILE.unlink(missing_ok=True)
    except Exception:
        pass


# ---------------------------------------------------------------------------
# tool discovery
# ---------------------------------------------------------------------------

def _macho_arch(path: Path) -> str | None:
    """Reads a Mach-O binary's CPU type directly from its header, so a
    bundled binary built for the wrong Mac architecture (e.g. an arm64
    binary shipped for an Intel Mac) never gets silently invoked - it would
    just fail with 'Bad CPU type in executable' at run time otherwise."""
    try:
        with open(path, "rb") as f:
            magic = f.read(4)
            if magic == b"\xcf\xfa\xed\xfe":
                cputype = struct.unpack("<i", f.read(4))[0]
            elif magic == b"\xfe\xed\xfa\xcf":
                cputype = struct.unpack(">i", f.read(4))[0]
            else:
                return None
        if cputype == 0x0100000C:
            return "arm64"
        if cputype == 0x01000007:
            return "x86_64"
        return None
    except Exception:
        return None


def find_tool(name: str) -> str | None:
    if IS_WINDOWS and not name.endswith(".exe"):
        name += ".exe"
    bundled = BIN_DIR / name
    if bundled.exists() and os.access(bundled, os.X_OK):
        arch = None if IS_WINDOWS else _macho_arch(bundled)
        if arch is None or arch == machine_arch():
            return str(bundled)
        # wrong-architecture binary bundled in the app - ignore it, let the
        # caller fall back to PATH / a fresh download for the right arch.
    return shutil.which(name)


_pmd3_ok_cache = {"ok": None, "time": 0.0}


def has_pymobiledevice3() -> bool:
    # Проверка запускает Python-процесс (импорт библиотеки) — не самый дешёвый
    # вызов, а /api/status дёргается при загрузке, после входа и раз в минуту.
    # Результат в рамках сессии не меняется: раз заработало — так и будет.
    # Поэтому положительный ответ кешируем навсегда, а отрицательный
    # перепроверяем не чаще раза в 30 с (чтобы после доустановки он «ожил»).
    c = _pmd3_ok_cache
    if c["ok"] is True:
        return True
    if c["ok"] is False and (time.time() - c["time"]) < 30:
        return False
    try:
        # Import something deep enough to actually exercise the compiled
        # dependencies (cryptography's Rust extension in particular) - a
        # bare `import pymobiledevice3` can succeed even when the install
        # is broken (e.g. wrong-architecture wheel), since the failure
        # only happens once lockdown.py is actually loaded.
        result = subprocess.run(
            [PYTHON_EXE, "-c", "import pymobiledevice3.lockdown"],
            capture_output=True,
            timeout=20, **NO_CONSOLE)
        ok = result.returncode == 0
    except Exception:
        ok = False
    c["ok"], c["time"] = ok, time.time()
    return ok


def get_status() -> dict:
    return {
        "pymobiledevice3": has_pymobiledevice3(),
        "ipatool": find_tool("ipatool") is not None,
        "zsign": find_tool("zsign") is not None,
    }


# ---------------------------------------------------------------------------
# subprocess helpers
# ---------------------------------------------------------------------------

def _kill_tree(proc) -> None:
    """Гасит процесс вместе с его детьми. Иначе ребёнок держит трубу вывода,
    и ожидание вывода после таймаута висит вечно (окно «загружаю» до перезапуска)."""
    try:
        if IS_WINDOWS:
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)],
                           capture_output=True, timeout=15, **NO_CONSOLE)
        else:
            os.killpg(proc.pid, signal.SIGKILL)
    except Exception:
        pass
    try:
        proc.kill()
    except Exception:
        pass


def _run_bounded(cmd: list, timeout, stdin_payload: str | None = None):
    """Как subprocess.run, но таймаут соблюдается всегда: (код, вывод, ошибки, вышло_время)."""
    proc = subprocess.Popen(
        cmd, stdin=subprocess.PIPE if stdin_payload is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        start_new_session=not IS_WINDOWS, **NO_CONSOLE)
    try:
        out, err = proc.communicate(stdin_payload, timeout=timeout)
        return proc.returncode, out or "", err or "", False
    except subprocess.TimeoutExpired:
        _kill_tree(proc)
        try:
            out, err = proc.communicate(timeout=5)
        except Exception:
            out, err = "", ""
            for pipe in (proc.stdout, proc.stderr):
                try:
                    pipe.close()
                except Exception:
                    pass
        return 1, out or "", err or "", True


def run(cmd: list[str], timeout: int | None = 300) -> tuple[int, str, str]:
    try:
        rc, out, err, timed_out = _run_bounded(cmd, timeout)
        if timed_out:
            return 1, "", "timed out"
        return rc, out, err
    except Exception as e:
        return 1, "", str(e)


def pmd3(*args: str, timeout: int | None = 120) -> tuple[int, str, str]:
    # -W ignore: the system Python 3.9 that ships with Apple's Command Line
    # Tools is built against LibreSSL, and urllib3 (a pymobiledevice3
    # dependency) prints a NotOpenSSLWarning about it on every single
    # invocation. It's harmless noise, not a real error, but it was
    # polluting the error text shown to the user (e.g. "no device
    # connected" would get buried under this warning). Suppressing all
    # Python warnings for this subprocess is the clean fix.
    return run([PYTHON_EXE, "-W", "ignore", "-m", "pymobiledevice3", *args], timeout=timeout)


# ---------------------------------------------------------------------------
# first-run setup (pip install pymobiledevice3, download ipatool/zsign)
# ---------------------------------------------------------------------------

def python_candidates() -> list:
    """Все питоны, какие есть на этом Маке, от самого подходящего к запасным.
    На старых системах /usr/bin/python3 - это Python 3.8 из инструментов Xcode:
    он запускается, но библиотека для iPhone под него уже не выпускается, да и
    pip там настолько старый, что не умеет читать современные пакеты."""
    if IS_WINDOWS:
        return [PYTHON_EXE]
    found = []
    versions = sorted(Path("/Library/Frameworks/Python.framework/Versions").glob("3.*"),
                      key=lambda x: [int(n) for n in x.name.split(".") if n.isdigit()],
                      reverse=True)
    for folder in versions:
        exe = folder / "bin" / "python3"
        if exe.exists():
            found.append(str(exe))
    for extra in ("/opt/homebrew/bin/python3", "/usr/local/bin/python3",
                  sys.executable, "/usr/bin/python3"):
        if extra and extra not in found and Path(extra).exists():
            found.append(extra)
    return found


def interpreter_version(exe: str) -> tuple:
    try:
        out = subprocess.run([exe, "-c", "import sys; print('%d.%d' % sys.version_info[:2])"],
                             capture_output=True, text=True, timeout=20, **NO_CONSOLE).stdout.strip()
        return tuple(int(x) for x in out.split("."))
    except Exception:
        return (0, 0)


def interpreter_has_library(exe: str) -> bool:
    try:
        return subprocess.run([exe, "-c", "import pymobiledevice3"],
                              capture_output=True, timeout=40, **NO_CONSOLE).returncode == 0
    except Exception:
        return False


def python_with_library() -> str | None:
    """Питон, у которого библиотека для iPhone уже стоит."""
    for exe in python_candidates():
        if interpreter_has_library(exe):
            return exe
    return None


def switch_python_if_needed() -> None:
    """Программу запускает короткий скрипт внутри приложения, и он может
    выбрать не тот питон - например Python 3.8 из инструментов Xcode. Если
    у него нет библиотеки, а у соседнего есть, перезапускаемся на соседнем."""
    if IS_WINDOWS or os.environ.get("SIDEKIT_PYSWITCH") == "1":
        return
    if has_pymobiledevice3():
        return
    better = python_with_library()
    if not better or Path(better).resolve() == Path(sys.executable).resolve():
        return
    os.environ["SIDEKIT_PYSWITCH"] = "1"
    if IS_WINDOWS and better.lower().endswith("python.exe"):
        windowless = Path(better).with_name("pythonw.exe")
        if windowless.exists():
            better = str(windowless)
    try:
        os.execv(better, [better, os.path.abspath(__file__)] + sys.argv[1:])
    except Exception:
        pass


def python_for_install() -> str:
    """Куда ставить библиотеку: нужен Python 3.9 и новее."""
    for exe in python_candidates():
        if interpreter_version(exe) >= (3, 9):
            return exe
    return sys.executable


# Библиотека для работы с iPhone закреплена на конкретной проверенной версии.
# Источник - официальный PyPI (https://pypi.org/project/pymobiledevice3/10.3.1/),
# отпечаток взят оттуда же. Именно на ней проверена работа с iOS 26.3.1.
PMD3_VERSION = "10.3.1"
PMD3_WHEEL = "pymobiledevice3-10.3.1-py3-none-any.whl"
PMD3_SHA256 = "c087212ba0e3e9be431d069969658df1b86b45b8d0ea262835ce9e23aa4436fc"
PMD3_URL = ("https://files.pythonhosted.org/packages/3a/81/"
            "8677fbceb774eca9978519fdd1048202f2d5a71649490bf98f0e1a0b851e/"
            + PMD3_WHEEL)


def download_verified_wheel(log: list) -> Path | None:
    """Качает закреплённый файл библиотеки и сверяет отпечаток. Не совпал -
    не ставим: это тот файл, который потом работает с телефоном."""
    try:
        data = _fetch(PMD3_URL, timeout=180)
    except Exception as e:
        log.append("Не удалось скачать проверенный файл библиотеки: " + str(e)[:120])
        return None
    actual = hashlib.sha256(data).hexdigest()
    if actual != PMD3_SHA256:
        log.append("Отпечаток файла библиотеки не совпал — установка отменена.")
        remember_error("установка библиотеки", "SHA-256 " + actual + " вместо " + PMD3_SHA256)
        return None
    target = USER_BIN_DIR / PMD3_WHEEL
    USER_BIN_DIR.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    log.append("Файл библиотеки скачан, отпечаток совпал (" + actual[:16] + "…).")
    return target


def smoke_test(log: list) -> bool:
    """Проверка после установки: библиотека должна не просто импортироваться,
    а реально отвечать на две команды."""
    ok = True
    for title, args in (("usbmux list", ["usbmux", "list"]),
                        ("apps list", ["apps", "list", "--no-color"])):
        try:
            result = subprocess.run([PYTHON_EXE, "-W", "ignore", "-m", "pymobiledevice3"] + args,
                                    capture_output=True, text=True, timeout=90, **NO_CONSOLE)
            head = (result.stdout or result.stderr or "").strip().replace("\n", " ")[:160]
            if result.returncode == 0:
                log.append("проверка «" + title + "»: отвечает · " + (head or "пусто"))
            else:
                # Без подключённого телефона «apps list» законно не отвечает -
                # это не поломка установки.
                log.append("проверка «" + title + "»: код " + str(result.returncode) + " · " + head)
                if title == "usbmux list":
                    ok = False
        except Exception as e:
            log.append("проверка «" + title + "»: не выполнилась (" + str(e)[:100] + ")")
            ok = False
    return ok


def pip_install_pymobiledevice3(log: list) -> bool:
    log.append("Устанавливаю pymobiledevice3...")
    # --force-reinstall --no-cache-dir matters here: if a previous install
    # left behind a wheel compiled for the wrong CPU architecture (e.g.
    # installed once under Rosetta, run another time natively), a plain
    # --upgrade can think the "same version" is already satisfied and skip
    # reinstalling it, leaving the broken files in place.
    target = python_for_install()
    if Path(target).resolve() != Path(sys.executable).resolve():
        log.append("Ставлю в подходящий Python: " + target)

    # Старый pip не умеет читать современные пакеты и падает на pyproject.toml -
    # именно это происходит на Python 3.8 из инструментов Xcode.
    log.append("Обновляю сам pip...")
    run([target, "-m", "pip", "install", "--user", "--upgrade",
         "pip", "setuptools", "wheel"], timeout=300)

    wheel = download_verified_wheel(log)
    package = str(wheel) if wheel else "pymobiledevice3==" + PMD3_VERSION
    if not wheel:
        log.append("Ставлю закреплённую версию " + PMD3_VERSION + " обычным способом.")
    # --prefer-binary и запрет сборки для cryptography/cffi: на старых Маках
    # pip выбирал версию без готового файла и лез собирать её из исходников,
    # для чего нужен компилятор Rust. Готовые файлы под эти системы есть,
    # надо лишь запретить pip выбирать те, которых нет.
    cmd = [
        target, "-m", "pip", "install", "--user",
        "--upgrade", "--force-reinstall", "--no-cache-dir",
        "--prefer-binary", "--only-binary=cryptography,cffi", package,
    ]
    rc, out, err = run(cmd, timeout=900)
    if rc != 0 and "only-binary" not in (err or ""):
        log.append("Пробую ещё раз, разрешив сборку из исходников...")
        rc, out, err = run([c for c in cmd if not c.startswith("--only-binary")], timeout=900)
    if rc != 0 and "externally-managed-environment" in err:
        log.append("Повторяю установку с --break-system-packages...")
        rc, out, err = run(cmd + ["--break-system-packages"], timeout=300)
    if rc == 0:
        log.append("pymobiledevice3 " + PMD3_VERSION + " установлен.")
        smoke_test(log)
        if Path(target).resolve() != Path(sys.executable).resolve():
            log.append("Перезапускаю программу на этом Python...")
            restart_with_python(target)
        return True
    log.append(f"Не удалось установить pymobiledevice3: {err.strip()[-800:]}")
    return False


def machine_arch() -> str:
    """Returns 'arm64' or 'x86_64' for the actual CPU, not the interpreter's
    architecture. platform.machine() is unreliable here: if Python itself is
    an Intel build running under Rosetta on an Apple Silicon Mac, it reports
    'x86_64' even though the machine can (and should) use the arm64 build."""
    if IS_WINDOWS:
        return "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "x86_64"
    try:
        result = subprocess.run(
            ["sysctl", "-n", "hw.optional.arm64"], capture_output=True, text=True, timeout=5, **NO_CONSOLE)
        if result.stdout.strip() == "1":
            return "arm64"
        if result.stdout.strip() == "0":
            return "x86_64"
    except Exception:
        pass
    return "arm64" if platform.machine() == "arm64" else "x86_64"


_MACHO_MAGICS = {
    b"\xfe\xed\xfa\xce",  # Mach-O 32-bit
    b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf",  # Mach-O 64-bit
    b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe",  # fat/universal binary
    b"\xbe\xba\xfe\xca",
}


def _is_macho_binary(path: Path) -> bool:
    try:
        with open(path, "rb") as f:
            return f.read(4) in _MACHO_MAGICS
    except Exception:
        return False


def _extract_binary_from_tar(archive_path: Path, tmp: Path, preferred_name: str, log: list) -> Path | None:
    """Finds the actual tool binary inside a downloaded release tarball.
    Tar metadata (names, exec bits) isn't always trustworthy across
    projects/CI pipelines, so the reliable check is the file's own bytes:
    a real macOS executable starts with a Mach-O magic number no matter
    what it's called or how it's nested. Falls back to exact-name / largest
    file only if nothing looks like a real binary (and logs what it saw, so
    a repeat failure is diagnosable instead of a dead end)."""
    with tarfile.open(archive_path) as t:
        t.extractall(tmp)

    all_files = [p for p in tmp.rglob("*") if p.is_file()]
    listing = ", ".join(f"{p.relative_to(tmp)} ({p.stat().st_size}b)" for p in all_files[:12])
    log.append(f"  внутри архива {len(all_files)} файл(ов): {listing or '(пусто)'}")

    macho = [p for p in all_files if _is_macho_binary(p)]
    if macho:
        return max(macho, key=lambda p: p.stat().st_size)

    exact = [p for p in all_files if p.name == preferred_name]
    if exact:
        return exact[0]

    if all_files:
        return max(all_files, key=lambda p: p.stat().st_size)

    return None


def _adhoc_codesign(path: Path) -> None:
    """Ad-hoc code-signs a bundled binary (ipatool/zsign). Without ANY code
    signature, macOS can't verify "this is the same trusted binary" between
    separate process launches, so Keychain access grants ("Always Allow")
    never persist for it - every operation re-triggers the permission
    dialog no matter what's clicked. An ad-hoc signature (no paid Apple
    Developer certificate needed) still gives the binary a stable identity
    hash that macOS CAN track, which is what actually lets "Always Allow"
    stick. Best-effort: if codesign isn't available or fails, we just
    carry on with the unsigned binary as before.
    """
    if not IS_MAC:
        return
    try:
        subprocess.run(
            ["codesign", "--force", "-s", "-", str(path)],
            capture_output=True, timeout=30, **NO_CONSOLE)
    except Exception:
        pass


def fetch_github_binary(repo: str, matcher, binary_name: str, log: list) -> bool:
    log.append(f"Скачиваю {binary_name} с GitHub ({repo})...")
    try:
        req = urllib.request.Request(
            f"https://api.github.com/repos/{repo}/releases/latest",
            headers={"User-Agent": USER_AGENT},
        )
        with urllib.request.urlopen(req, timeout=30) as r:
            data = json.load(r)
        assets = data.get("assets", [])
        asset = next((a for a in assets if matcher(a["name"])), None)
        if asset is None:
            available = ", ".join(a["name"] for a in assets) or "(список пуст)"
            log.append(f"{binary_name}: не нашёл подходящую сборку под этот Mac в последнем релизе. Доступны: {available}")
            return False
        with tempfile.TemporaryDirectory() as tmp_str:
            tmp = Path(tmp_str)
            archive_path = tmp / asset["name"]
            urllib.request.urlretrieve(asset["browser_download_url"], archive_path)
            found = _extract_binary_from_tar(archive_path, tmp, binary_name, log)
            if found is None:
                log.append(f"{binary_name}: не нашёл исполняемый файл внутри архива.")
                return False
            BIN_DIR.mkdir(parents=True, exist_ok=True)
            dest = BIN_DIR / binary_name
            shutil.copy2(found, dest)
            dest.chmod(0o755)
            _adhoc_codesign(dest)
            log.append(f"{binary_name}: готово ({dest}).")
            return True
    except Exception as e:
        log.append(f"{binary_name}: ошибка - {e}")
        return False


def install_ipatool(log: list) -> bool:
    arch = "arm64" if machine_arch() == "arm64" else "amd64"
    system = "windows" if IS_WINDOWS else "macos"
    log.append(f"  система: {system}, архитектура: {arch}")
    return fetch_github_binary(
        "majd/ipatool", lambda n: n.endswith(f"{system}-{arch}.tar.gz"),
        "ipatool.exe" if IS_WINDOWS else "ipatool", log,
    )


def install_zsign(log: list) -> bool:
    if IS_MAC and machine_arch() != "arm64":
        log.append("zsign под Intel-Маки в свежих выпусках не публикуют. "
                   "Для скачивания и установки приложений через Apple ID он не нужен - пропускаю.")
        return True

    if IS_WINDOWS:
        log.append("zsign под Windows не публикуют — пропускаю "
                   "(он нужен только для переподписи не-AppStore .ipa).")
        return False
    arch = machine_arch()
    log.append(f"  определил архитектуру Mac как: {arch}")
    ok = fetch_github_binary("zhlynn/zsign", lambda n: n == f"zsign-macos-{arch}.tar.gz", "zsign", log)
    if not ok:
        log.append(
            "zsign не критичен для скачивания приложений через Apple ID - можно пропустить "
            "(его проект пока не всегда публикует сборку под Intel Mac для каждой версии)."
        )
    return ok


_setup_jobs: dict = {}
_setup_lock = threading.Lock()

SETUP_STEPS = {
    "pymobiledevice3": lambda log: pip_install_pymobiledevice3(log),
    "ipatool": lambda log: install_ipatool(log),
    "zsign": lambda log: install_zsign(log),
}


def start_setup_step(name: str) -> dict:
    """Запускает доустановку в фоне. Раньше окно ждало ответа на один запрос, а
    установка библиотеки идёт минутами - и окно обрывало запрос по своему
    таймауту («The request timed out»), хотя установка ещё шла."""
    worker = SETUP_STEPS.get(name)
    if worker is None:
        return {"ok": False, "error": "Неизвестный шаг: " + str(name)}
    with _setup_lock:
        job = _setup_jobs.get(name)
        if job and job.get("running"):
            return {"ok": True, "started": True, "already": True}
        job = {"running": True, "done": False, "ok": None, "log": []}
        _setup_jobs[name] = job

    def run_step():
        try:
            result = worker(job["log"])
        except Exception as e:
            job["log"].append("Сбой: " + str(e))
            result = False
        job["ok"] = bool(result)
        job["running"] = False
        job["done"] = True

    threading.Thread(target=run_step, daemon=True).start()
    return {"ok": True, "started": True}


def setup_step_state(name: str) -> dict:
    job = _setup_jobs.get(name)
    if not job:
        return {"running": False, "done": False, "log": []}
    return {"running": job["running"], "done": job["done"],
            "ok": job["ok"], "log": list(job["log"])}


def run_setup() -> dict:
    log: list[str] = []
    status = get_status()
    if not status["pymobiledevice3"]:
        pip_install_pymobiledevice3(log)
    if not status["ipatool"]:
        install_ipatool(log)
    if not status["zsign"]:
        install_zsign(log)
    return {"log": log, "status": get_status()}


# ---------------------------------------------------------------------------
# ipatool-backed actions
# ---------------------------------------------------------------------------

PASSPHRASE_FILE = LOCK_DIR / "ipatool.passphrase"


def ipatool_keychain_args() -> list:
    """Пароль файловой связки ipatool, на всех платформах.

    На Маке сессию тоже держим в файле (SIDEKIT_KEYRING_DIR в окружении),
    а не в связке ключей: связка пускает к записи только ту сборку ipatool,
    что её создала, поэтому после каждого обновления движка macOS спрашивала
    пароль при каждом действии. Файл с паролем этого не требует. Пароль
    создаётся один раз, лежит в папке данных, никому не показывается."""
    try:
        if PASSPHRASE_FILE.exists():
            secret = PASSPHRASE_FILE.read_text(encoding="utf-8").strip()
        else:
            import secrets
            secret = secrets.token_urlsafe(24)
            LOCK_DIR.mkdir(parents=True, exist_ok=True)
            PASSPHRASE_FILE.write_text(secret, encoding="utf-8")
            try:
                os.chmod(PASSPHRASE_FILE, 0o600)
            except Exception:
                pass
        if secret:
            return ["--keychain-passphrase", secret]
    except Exception:
        pass
    return []


# ---------------------------------------------------------------------------
# macOS Keychain access for ipatool's saved Apple ID session
#
# ipatool keeps its session in one login-keychain entry and, when it creates
# that entry itself, locks it to "the exact binary that wrote it" (path +
# code signature). The moment SideKit moves - a rebuild, a copy to
# /Applications - that identity no longer matches, and macOS falls back to
# asking for the keychain password on EVERY access. Worse, when the answer
# doesn't satisfy it, ipatool doesn't report a permission problem at all:
# the lookup just comes back empty and it says the account "could not be
# found in the keyring", so downloads fail at 0% while the app still thinks
# it's logged in.
#
# The fix is to own the entry instead of letting ipatool create it: an
# entry created with `-A` is readable without any prompt, and ipatool then
# UPDATES it rather than creating a new one - and updating never changes
# the access rules. So the prompt is gone for good, including after the app
# is moved or rebuilt.
# ---------------------------------------------------------------------------

KEYCHAIN_SERVICE = "ipatool-auth.service"
# Папка файловой связки ipatool (см. ipatool_keychain_args): задаётся в
# окружении, чтобы ВСЕ вызовы ipatool-детей хранили сессию в файле.
KEYRING_DIR = LOCK_DIR / "keyring"
os.environ["SIDEKIT_KEYRING_DIR"] = str(KEYRING_DIR)
KEYCHAIN_ACCOUNT = "account"


def prepare_keychain_slot() -> None:
    """Clears out ipatool's keychain entry right before a login, so ipatool
    creates a fresh one itself.

    An earlier version pre-created an empty entry with `-A` (readable with no
    password) hoping ipatool would just fill it in. It doesn't: the session
    never got written, the entry stayed empty, and every download then died
    with "failed to unmarshal json: unexpected end of JSON input" - a signed-
    in-looking app that could not download a thing. Letting ipatool own its
    own entry is what actually works; the password prompts this was meant to
    avoid only appeared because the entry had been created by a copy of
    ipatool living at a different path."""
    if not IS_MAC:
        # Windows keeps ipatool's session in the Credential Manager, which it
        # manages itself - there is nothing to clear out here.
        return
    run(["security", "delete-generic-password", "-s", KEYCHAIN_SERVICE], timeout=15)


def keychain_has_session() -> bool:
    """Whether a session was really stored. `security` can read the entry
    without a prompt only when ipatool marked it accessible, so an
    unreadable-but-present entry counts as stored too - what matters here is
    that it is not empty."""
    if not IS_MAC:
        # No equivalent check on Windows; ipatool's own "auth info" is the
        # authority there, and it is consulted separately.
        return True
    try:
        result = subprocess.run(
            ["security", "find-generic-password", "-s", KEYCHAIN_SERVICE,
             "-a", KEYCHAIN_ACCOUNT, "-w"],
            capture_output=True, text=True, timeout=8, **NO_CONSOLE)
    except Exception:
        return True   # could not check - don't cry wolf
    if result.returncode != 0:
        return True   # entry exists but isn't readable from here: fine
    return bool(result.stdout.strip())


# macOS guards Desktop / Downloads / Documents / iCloud Drive per app. SideKit
# gets no automatic pass there, and the failure is silent and cryptic: the
# file simply refuses to open with "Operation not permitted", buried in a
# Python traceback. Since ~/Desktop is exactly where .ipa files naturally
# live, this needs to be caught early and explained in one sentence.
TCC_HINT = (
    "macOS не разрешает SideKit доступ к этой папке.\n\n"
    "Открой Системные настройки → Конфиденциальность и безопасность → "
    "Полный доступ к диску, нажми «+», выбери /Applications/SideKit.app "
    "и включи переключатель. Потом перезапусти SideKit.\n\n"
    "Либо просто держи .ipa в другой папке — например в Загрузках "
    "внутри папки SideKit."
)


def check_readable(path: str) -> str | None:
    """None if the file can actually be read, otherwise a ready-to-show
    explanation. Checked up front because the same block hits mid-install
    otherwise, after the progress bar has already started moving."""
    try:
        with open(path, "rb") as f:
            f.read(1)
        return None
    except PermissionError:
        return f"Не удалось прочитать файл:\n{path}\n\n{TCC_HINT}"
    except FileNotFoundError:
        return f"Файл не найден:\n{path}"
    except Exception as e:
        return f"Не удалось открыть файл:\n{path}\n\n{e}"


def check_writable_dir(directory: Path) -> str | None:
    """Same idea for the download destination: better to say why now than to
    let ipatool die at 0% with a permissions error nobody can read."""
    probe = directory / ".sidekit-write-test"
    try:
        directory.mkdir(parents=True, exist_ok=True)
        probe.write_bytes(b"")
        probe.unlink(missing_ok=True)
        return None
    except PermissionError:
        return f"Не удалось записать в папку:\n{directory}\n\n{TCC_HINT}"
    except Exception as e:
        return f"Не удалось записать в папку:\n{directory}\n\n{e}"


def _looks_like_lost_session(text: str) -> bool:
    low = (text or "").lower()
    return "keyring" in low or "failed to get account" in low


LOGIN_STATE_FILE = LOCK_DIR / "login_state.json"


def _write_login_state(email: str, native: bool = False) -> None:
    try:
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        LOGIN_STATE_FILE.write_text(
            json.dumps({"logged_in": True, "email": email, "native": native}),
            encoding="utf-8")
    except Exception:
        pass


def _clear_login_state() -> None:
    try:
        LOGIN_STATE_FILE.unlink(missing_ok=True)
    except Exception:
        pass


_auth_status_cache = {"time": 0.0, "value": None}


def _read_login_state() -> dict:
    try:
        if LOGIN_STATE_FILE.exists():
            data = json.loads(LOGIN_STATE_FILE.read_text(encoding="utf-8"))
            if data.get("logged_in"):
                return {"logged_in": True, "email": data.get("email", ""),
                        "native": bool(data.get("native"))}
    except Exception:
        pass
    return {"logged_in": False}


def ipatool_auth_status() -> dict:
    """Asks ipatool itself who is signed in - it owns the session, so it is
    the only source that can't drift out of sync with reality.

    This used to be answered from a local file instead, because `auth info`
    reads the keychain and that used to pop a macOS password dialog on every
    single launch. Now that SideKit owns the keychain entry and keeps it
    freely readable (see prepare_keychain_slot), asking costs milliseconds
    and no dialog. The local file is kept only as an answer for the case
    where ipatool CAN'T be asked.

    Nothing here erases the saved login on a mere timeout: a check that
    can't complete means "unknown", not "signed out". Treating those as the
    same thing is what silently logged the account out mid-session while the
    saved session was in fact perfectly fine."""
    now = time.time()
    cached = _auth_status_cache["value"]
    if cached and now - _auth_status_cache["time"] < 30:
        return cached
    if cached:
        # Ответ устарел: окну отдаём прежний сразу, свежий спрашиваем в фоне.
        # ipatool отвечает 2–5 с (холодный — дольше), окно ждать не должно.
        if _auth_status_lock.acquire(blocking=False):
            def refresh():
                try:
                    _auth_status_refresh()
                finally:
                    _auth_status_lock.release()
            threading.Thread(target=refresh, daemon=True).start()
        return cached
    with _auth_status_lock:          # один вопрос к ipatool за раз
        cached = _auth_status_cache["value"]
        if cached and time.time() - _auth_status_cache["time"] < 30:
            return cached
        return _auth_status_refresh()


_auth_status_lock = threading.Lock()


def _auth_status_refresh() -> dict:
    now = time.time()
    tool = active_ipatool()
    status = None
    if tool:
        try:
            result = subprocess.run(
                [tool, "auth", "info", "--non-interactive", "--format", "json"]
                + ipatool_keychain_args(),
                capture_output=True, text=True, timeout=25, **NO_CONSOLE)
            # ipatool reports failures on stderr, so reading stdout alone
            # leaves "not signed in" looking like "couldn't tell" - and the
            # fallback to the local record then claims an account is signed
            # in when its session is long gone.
            for line in reversed(((result.stdout or "") + (result.stderr or "")).strip().splitlines()):
                line = line.strip()
                if line.startswith("{"):
                    data = json.loads(line)
                    status = (
                        {"logged_in": True, "email": data.get("email", "")}
                        if data.get("success") else {"logged_in": False}
                    )
                    break
        except Exception:
            status = None  # includes the timeout case: simply unknown

    if status is None:
        status = _read_login_state()
    elif status["logged_in"]:
        _write_login_state(status.get("email", ""))
    else:
        # ipatool не видит сессии. Но родной вход GrandSlam её и не кладёт в
        # связку ipatool (Apple разорвала «вход → скачивание»), поэтому если у
        # нас записан родной вход — уважаем его, а не стираем.
        local = _read_login_state()
        if local.get("logged_in") and local.get("native"):
            status = local
        else:
            _clear_login_state()

    _auth_status_cache.update({"time": now, "value": status})
    return status


def _invalidate_auth_status() -> None:
    _auth_status_cache.update({"time": 0.0, "value": None})


def ipatool_logout() -> dict:
    """Signs out on this Mac by dropping the saved session, so another Apple
    ID can be used - swapping between two family phones is the normal case.

    Deliberately does NOT call `ipatool auth revoke`: that asks Apple to
    invalidate the token account-wide, which would also sign the account out
    somewhere else. Removing the local copy is what "выйти" should mean."""
    if IS_MAC:
        run(["security", "delete-generic-password", "-s", KEYCHAIN_SERVICE], timeout=15)
    else:
        # ipatool owns the stored credential on Windows, so ask it to drop it.
        tool = active_ipatool()
        if tool:
            run([tool, "auth", "revoke", "--non-interactive", "--format", "json"]
                + ipatool_keychain_args(), timeout=30)
    _clear_login_state()
    _invalidate_auth_status()
    return {"ok": True}


# Почтовые домены, с которых обычно и заводят Apple ID. Нужны, чтобы поймать
# опечатку в один символ: gmial.com, iclod.com, yandx.ru.
COMMON_MAIL_DOMAINS = [
    "icloud.com", "me.com", "mac.com", "gmail.com", "googlemail.com",
    "yandex.ru", "ya.ru", "mail.ru", "bk.ru", "inbox.ru", "list.ru",
    "outlook.com", "hotmail.com", "live.com", "rambler.ru", "yahoo.com",
]


def known_apple_ids() -> set:
    """Apple ID, которые в этой программе уже встречались: прошлый вход и
    аккаунты, которыми куплены приложения на телефоне. Apple принципиально не
    отвечает, существует ли аккаунт (защита от перебора), поэтому сверять
    введённое можно только с тем, что известно нам самим."""
    found = set()
    state = _read_login_state()
    if state.get("email"):
        found.add(state["email"].strip().lower())
    # Раньше сюда добавлялись владельцы из базы известных приложений. База
    # едет в установщике с моего телефона, поэтому на чужом компьютере первый
    # же вход упирался в «раньше вход был как din1337@icloud.com». Сверять
    # можно только с тем, чем входили на ЭТОМ компьютере.
    return found


def suspicious_login(email: str) -> str:
    """Возвращает предупреждение, если логин похож на опечатку. Пустая строка -
    возражений нет."""
    email = email.strip().lower()
    domain = email.split("@")[-1]

    known = known_apple_ids()
    if known and email not in known:
        close = difflib.get_close_matches(email, list(known), n=1, cutoff=0.75)
        if close:
            return ("Похоже на опечатку: раньше вход был как " + close[0]
                    + ", а сейчас введено " + email + ".")
        return ("Этим Apple ID здесь ещё не пользовались. Раньше вход был как "
                + sorted(known)[0] + ".")

    if domain not in COMMON_MAIL_DOMAINS:
        close = difflib.get_close_matches(domain, COMMON_MAIL_DOMAINS, n=1, cutoff=0.8)
        if close:
            return "Похоже на опечатку в почте: " + domain + " вместо " + close[0] + "?"
    return ""


_login_running = False


# ---------------------------------------------------------------------------
# Родной вход Apple через GrandSlam (SRP) — работает там, где ipatool ловит 403.
# Apple закрыла старый парольный вход в магазин; современный путь — GrandSlam с
# anisette (доказательством настоящего Мака). SideKit добывает anisette из родной
# AOSKit (bin/anisette). Пароль обрабатывается локально и не сохраняется.
# ВАЖНО: этот вход подтверждает Apple ID и проходит 2FA, но НЕ выдаёт токен
# скачивания (Apple разорвала связь «вход → скачивание» — это отдельная стена).
# ---------------------------------------------------------------------------
def native_login_available() -> bool:
    # Если есть пропатченный ipatool (sapfix) — он делает и вход, И сессию для
    # скачивания, поэтому родной GrandSlam-вход больше не нужен (он давал вход
    # без сессии, и скачивание падало с «keyring»). Отдаём предпочтение ipatool.
    if (BIN_DIR / ("ipatool-fixed.exe" if IS_WINDOWS else "ipatool-fixed")).exists() \
            or (USER_BIN_DIR / ("ipatool-fixed.exe" if IS_WINDOWS else "ipatool-fixed")).exists():
        return False
    if not IS_MAC or not ANISETTE_GEN.exists():
        return False
    try:
        import srp._pysrp  # noqa: F401
        from cryptography.hazmat.primitives.ciphers import Cipher  # noqa: F401
        return True
    except Exception:
        return False


def _native_anisette() -> dict | None:
    try:
        out = subprocess.run([str(ANISETTE_GEN)], capture_output=True, text=True,
                             timeout=20, **NO_CONSOLE)
        d = json.loads(out.stdout or "{}")
        if d.get("X-Apple-I-MD") and d.get("X-Apple-I-MD-M"):
            return d
    except Exception as e:
        remember_error("anisette", str(e)[:150])
    return None


def native_grandslam_login(email: str, password: str, auth_code: str | None = None) -> dict:
    """Родной вход GrandSlam. Возвращает те же формы, что ipatool_login:
    {ok:True} / {need2fa:True} / {bad_credentials:True} / {throttled...} — чтобы
    экран входа не пришлось переделывать."""
    import base64, hashlib, hmac, plistlib, uuid, locale
    import urllib.request, urllib.error
    from datetime import datetime, timezone
    import srp._pysrp as P
    from cryptography.hazmat.primitives import padding as _pad
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

    P.rfc5054_enable(); P.no_username_in_x()
    GSA = "https://gsa.apple.com/grandslam/GsService2"
    a = _native_anisette()
    if not a:
        return {"ok": False, "native_unavailable": True}
    email_l = email.strip().lower()
    srl = a.get("X-Apple-I-SRL-NO", "")
    devid = str(uuid.UUID(hashlib.md5((srl + " sidekit").encode()).hexdigest())).upper()
    loc = locale.getdefaultlocale()[0] or "en_US"
    MME = "<MacBookAir10,1> <Mac OS X;15.7.7;24H> <com.apple.AuthKit/1 (com.apple.akd/1.0)>"

    def cpd():
        return {"bootstrap": True, "icscrec": True, "pbe": False, "prkgen": True,
                "svct": "iCloud",
                "X-Apple-I-Client-Time": datetime.now(timezone.utc).replace(
                    microsecond=0).isoformat().replace("+00:00", "Z"),
                "X-Apple-I-TimeZone": "GMT", "loc": loc, "X-Apple-Locale": loc,
                "X-Apple-I-MD-RINFO": 17106176,
                "X-Apple-I-MD-LU": base64.b64encode(srl.upper().encode()).decode(),
                "X-Mme-Device-Id": devid, "X-Apple-I-SRL-NO": srl,
                "X-Apple-I-MD": a["X-Apple-I-MD"], "X-Apple-I-MD-M": a["X-Apple-I-MD-M"]}

    def post(params):
        body = {"Header": {"Version": "1.0.1"}, "Request": {"cpd": cpd()}}
        body["Request"].update(params)
        req = urllib.request.Request(GSA, data=plistlib.dumps(body), method="POST", headers={
            "Content-Type": "text/x-xml-plist", "Accept": "*/*",
            "User-Agent": "akd/1.0 CFNetwork/978.0.7 Darwin/18.7.0",
            "X-MMe-Client-Info": MME,
            "X-Apple-I-MD": a["X-Apple-I-MD"], "X-Apple-I-MD-M": a["X-Apple-I-MD-M"],
            "X-Apple-I-MD-RINFO": "17106176"})
        with urllib.request.urlopen(req, timeout=40) as r:
            return plistlib.loads(r.read())["Response"]

    def enc_pw(pw, salt, it, proto):
        p = hashlib.sha256(pw.encode()).digest()
        if proto == "s2k_fo":
            p = p.hex().encode()
        return hashlib.pbkdf2_hmac("sha256", p, salt, it, 32)

    def decrypt_spd(usr, data):
        K = usr.get_session_key()
        key = hmac.new(K, b"extra data key:", hashlib.sha256).digest()
        iv = hmac.new(K, b"extra data iv:", hashlib.sha256).digest()[:16]
        d = Cipher(algorithms.AES(key), modes.CBC(iv)).decryptor()
        raw = d.update(data) + d.finalize()
        u = _pad.PKCS7(128).unpadder()
        dec = (u.update(raw) + u.finalize()).lstrip()
        if not dec.startswith(b"<?xml") and not dec.startswith(b"bplist") and dec.startswith(b"<"):
            dec = (b'<?xml version="1.0" encoding="UTF-8"?><!DOCTYPE plist PUBLIC '
                   b'"-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/'
                   b'PropertyList-1.0.dtd"><plist version="1.0">' + dec + b'</plist>')
        return plistlib.loads(dec)

    def do_srp():
        usr = P.User(email_l, b"", hash_alg=P.SHA256, ng_type=P.NG_2048)
        _, A = usr.start_authentication()
        r = post({"A2k": A, "ps": ["s2k", "s2k_fo"], "u": email_l, "o": "init"})
        if "sp" not in r:
            return None, r.get("Status", {}).get("ec"), None
        usr.p = enc_pw(password, r["s"], r["i"], r["sp"])
        M1 = usr.process_challenge(r["s"], r["B"])
        if M1 is None:
            return None, -22406, None
        r2 = post({"c": r["c"], "M1": M1, "u": email_l, "o": "complete"})
        return usr, None, r2

    def id_token(spd):
        dsid = spd.get("DsPrsId") or spd.get("adsid")
        idms = spd.get("GsIdmsToken")
        return base64.b64encode(("%s:%s" % (dsid, idms)).encode()).decode()

    def factor_headers(spd):
        h = {"Content-Type": "text/x-xml-plist", "User-Agent": "Xcode",
             "Accept": "text/x-xml-plist", "Accept-Language": "en-us",
             "X-Apple-Identity-Token": id_token(spd),
             "X-Apple-App-Info": "com.apple.gs.xcode.auth",
             "X-Xcode-Version": "11.2 (11B41)", "X-MMe-Client-Info": MME,
             "X-Apple-I-MD": a["X-Apple-I-MD"], "X-Apple-I-MD-M": a["X-Apple-I-MD-M"],
             "X-Apple-I-MD-RINFO": "17106176", "X-Mme-Device-Id": devid,
             "X-Apple-I-SRL-NO": srl}
        return h

    try:
        usr, ec, r2 = do_srp()
        if usr is None:
            if ec == -20101:
                return {"ok": False, "throttled_native": True}
            return {"ok": False, "bad_credentials": True}
        st2 = (r2 or {}).get("Status", {})
        if r2.get("M2") is None:
            if st2.get("ec") == -22406:
                return {"ok": False, "bad_credentials": True}
            return {"ok": False, "error": st2.get("em") or "Вход не прошёл."}
        usr.verify_session(r2["M2"])
        if not usr.authenticated():
            return {"ok": False, "bad_credentials": True}
        au = st2.get("au")
        if au in ("trustedDeviceSecondaryAuth", "secondaryAuth"):
            spd = decrypt_spd(usr, r2["spd"])
            if not auth_code:
                # просим Apple прислать код на доверенные устройства
                try:
                    req = urllib.request.Request(
                        "https://gsa.apple.com/auth/verify/trusteddevice",
                        headers=factor_headers(spd))
                    urllib.request.urlopen(req, timeout=15).read()
                except Exception:
                    pass
                return {"ok": False, "need2fa": True}
            # проверяем код
            hh = factor_headers(spd); hh["security-code"] = auth_code.replace(" ", "")
            try:
                req = urllib.request.Request(
                    "https://gsa.apple.com/grandslam/GsService2/validate", headers=hh)
                urllib.request.urlopen(req, timeout=15).read()
            except urllib.error.HTTPError:
                return {"ok": False, "need2fa": True, "wrong_code": True,
                        "error": "Код не подошёл. Запроси новый и попробуй ещё раз."}
            # код принят — перелогиниваемся, теперь без 2FA
            usr2, ec2, r3 = do_srp()
            if usr2 and r3 and r3.get("M2") is not None:
                usr2.verify_session(r3["M2"])
                if usr2.authenticated():
                    return {"ok": True, "native": True}
            return {"ok": True, "native": True}
        return {"ok": True, "native": True}
    except urllib.error.HTTPError as e:
        return {"ok": False, "native_error": "HTTP %s" % e.code}
    except Exception as e:
        return {"ok": False, "native_error": str(e)[:200]}


def ipatool_login(email: str, password: str, auth_code: str | None, force: bool = False) -> dict:
    ensure_fixed_ipatool()          # рабочий ipatool (sapfix) — докачать, если его нет
    tool = active_ipatool()
    if not tool:
        return {"ok": False, "error": "ipatool не установлен"}
    # Apple на неверный пароль и на «нужен код» отвечает ОДНОЙ И ТОЙ ЖЕ
    # фразой ("2FA code is required") - различить их по ответу невозможно.
    # Поэтому явную чепуху вместо почты отсекаем сами, не спрашивая Apple:
    # иначе программа предлагает ввести код, которого никто не присылал.
    if not re.match(r"^[^@\s]+@[^@\s]+\.[A-Za-z]{2,}$", email.strip()):
        return {
            "ok": False,
            "bad_credentials": True,
            "error": "Это не похоже на Apple ID. Нужна почта целиком, например ivan@icloud.com.",
        }

    # Apple на неверный пароль отвечает тем же, что на «нужен код», поэтому
    # сомнительный логин отсекаем здесь - до того, как программа предложит
    # ввести код, которого никто не пришлёт.
    if not auth_code and not force:
        doubt = suspicious_login(email)
        if doubt:
            return {"ok": False, "confirm_login": True, "error": doubt}

    global _login_running
    _login_running = True

    # Родной вход GrandSlam — единственный, что сейчас проходит: старый вход
    # ipatool Apple глушит (403 / «hex digit»). Пробуем его на Маке первым; на
    # инфраструктурной неудаче тихо падаем на обычный ipatool ниже.
    if native_login_available():
        nat = native_grandslam_login(email, password, auth_code)
        if nat.get("ok"):
            _login_running = False
            _write_login_state(email, native=True)
            _invalidate_auth_status()
            return {"ok": True, "raw": "native grandslam"}
        if nat.get("need2fa"):
            _login_running = False
            return {"ok": False, "need2fa": True,
                    "wrong_code": bool(nat.get("wrong_code")),
                    "error": nat.get("error"), "raw": "native grandslam"}
        if nat.get("bad_credentials"):
            _login_running = False
            _clear_login_state(); _invalidate_auth_status()
            return {"ok": False, "bad_credentials": True,
                    "error": "Неверный Apple ID или пароль. Проверь почту и пароль."}
        if nat.get("throttled_native"):
            _login_running = False
            return {"ok": False, "error": (
                "Apple не приняла вход. Либо в Apple ID опечатка, либо Apple "
                "временно перекрыла вход после нескольких попыток подряд — "
                "тогда подожди 20–30 минут и войди ОДИН раз. Код придёт на "
                "другое устройство Apple с этим же Apple ID.")}
        # native_unavailable / native_error — молча пробуем обычный ipatool
        remember_error("родной вход", str(nat)[:150])

    refresh_anisette()               # свежее anisette в окружение перед входом
    prepare_keychain_slot()

    def build_cmd(binary: str) -> list:
        line = [binary, "auth", "login", "-e", email, "-p", password,
                "--non-interactive", "--format", "json"] + ipatool_keychain_args()
        if auth_code:
            line += ["--auth-code", auth_code]
        return line

    cmd = build_cmd(tool)
    # Длинный таймаут осознанно: ipatool 2.6.0 на ПЕРВОМ входе сам предупреждает
    # «preparing authentication; the first login may take a few minutes» — новый
    # SAP/GSA-вход Apple реально молотит минуты. Плюс на Маке в это время может
    # висеть диалог Связки ключей. Прежние 90с убивали ipatool на полпути →
    # вход «не получался» на ровном месте. Вход идёт фоновым заданием, так что
    # долгое ожидание окну уже не мешает.
    rc, out, err = run(cmd, timeout=300)

    # Apple иногда отвечает 404 на самом последнем шаге - когда отправляешь
    # код. Свежий ipatool сам выбирает, на какой сервер Apple идти, и порой
    # выбирает не тот. Пробуем ещё раз, а потом - запасной ipatool постарше,
    # который ходит по постоянному адресу.
    def looks_like_crash(text: str) -> bool:
        # Не ответ Apple, а падение самой программы: дамп горутин и регистров.
        low = (text or "").lower()
        return any(marker in low for marker in (
            "goroutine", "runtime.goexit", "fatal error:", "panic:", "signal sig"))

    def looks_like_apple_block(text: str) -> bool:
        # Apple может ответить и 403, и 404 - в обоих случаях дело не в пароле,
        # а в том, что свежий ipatool стучится не туда.
        low = text.lower()
        return "unexpected response from apple" in low

    if looks_like_crash((out or "") + (err or "")):
        remember_error("вход в Apple ID", "ipatool упал: " + ((err or out) or "")[:300])
        spare = ensure_legacy_ipatool()
        if spare and str(spare) != tool:
            rc, out, err = run(build_cmd(str(spare)), timeout=120)
            if not looks_like_crash((out or "") + (err or "")):
                remember_ipatool_choice(True)   # дальше работаем запасным

    if looks_like_apple_block((out or "") + (err or "")):
        remember_error("вход в Apple ID", "Apple отказала: " + ((err or out) or "")[:200])
        time.sleep(1.5)
        rc, out, err = run(build_cmd(tool), timeout=300)  # бывает разовым
    if looks_like_apple_block((out or "") + (err or "")):
        spare = ensure_legacy_ipatool()                   # при нужде докачает
        if spare and str(spare) != tool:
            time.sleep(1)
            rc, out, err = run(build_cmd(str(spare)), timeout=120)
            if not looks_like_apple_block((out or "") + (err or "")):
                # Запасной разговаривает с Apple - значит на этой машине
                # работать надо им, и дальше тоже (скачивание, поиск).
                remember_ipatool_choice(True)

    # Read BOTH streams. ipatool prints its result as JSON, but sends failures
    # (including "2FA code is required") to stderr - looking only at stdout is
    # why the app used to answer a code request with a plain error message and
    # never show the field to type the code into.
    combined = ((out or "") + "\n" + (err or "")).strip()
    success = None
    error_text = ""
    for line in reversed(combined.splitlines()):
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            parsed = json.loads(line)
        except Exception:
            continue
        success = parsed.get("success")
        error_text = str(parsed.get("error", ""))
        break

    _login_running = False
    lowered = (combined + " " + error_text).lower()

    # Неверный пароль Apple отдаёт вместе с упоминанием проверочного кода,
    # и программа честно показывала экран "введи код" — вводить туда было
    # нечего, потому что кода Apple не присылала. Ошибку логина проверяем
    # первой: не пускаем дальше, пока пароль не верный.
    bad_credentials = any(marker in lowered for marker in (
        "password was incorrect", "invalid credentials", "incorrect password",
        "account information was entered incorrectly", "invalid email",
        "unable to authenticate", "authentication failed", "invalid password",
        "wrong password", "-20101", "bad login", "invalid account",
    ))
    if bad_credentials:
        _clear_login_state()
        _invalidate_auth_status()
        return {
            "ok": False,
            "bad_credentials": True,
            "error": "Неверный Apple ID или пароль. Проверь почту и пароль и попробуй ещё раз.",
            "raw": combined,
        }

    wants_code = any(marker in lowered for marker in (
        "2fa", "auth-code", "auth code", "verification code", "code is required",
    ))
    if wants_code and not auth_code:
        # Apple has just sent the code to the user's devices; the app's only
        # job now is to ask for it.
        return {"ok": False, "need2fa": True, "raw": combined}
    if wants_code and auth_code:
        # Сюда же попадает случай «пароль неверный»: Apple отвечает так же,
        # как на неверный код, поэтому в тексте названы обе причины.
        return {"ok": False, "need2fa": True, "wrong_code": True,
                "error": ("Не подошло. Если код точно свежий — значит неверный "
                          "Apple ID или пароль: нажми «Ввести другой Apple ID» "
                          "и проверь их."),
                "raw": combined}

    ok = success if success is not None else (rc == 0)
    if ok and not keychain_has_session():
        # ipatool said yes but stored nothing. Reporting success here is what
        # produced the worst failure mode of all: an app that looks signed in
        # and fails every single download afterwards.
        _clear_login_state()
        _invalidate_auth_status()
        return {
            "ok": False,
            "error": (
                "Apple вход принял, но сессия не сохранилась в Связке ключей, "
                "поэтому скачивание работать не будет.\n\n"
                "Попробуй войти ещё раз. Если повторится — перезапусти SideKit "
                "и войди заново."
            ),
            "raw": out + err,
        }
    if ok:
        _write_login_state(email)
        _invalidate_auth_status()
        # Обновить отметку на рубильнике, чтобы новый Apple ID сразу попал в список.
        threading.Thread(target=guard_register, daemon=True).start()
        return {"ok": True, "raw": combined}

    remember_error("вход в Apple ID", combined)

    # Failed: hand back a sentence, not ipatool's JSON. "something went wrong"
    # is what Apple returns for a rejected code as well as for bad
    # credentials, so the message has to cover both without guessing.
    _invalidate_auth_status()
    low = combined.lower()
    human = error_text or _extract_error_text(combined)
    # Apple временно перекрыла этот способ входа (обычно после серии попыток
    # подряд) или вернула невнятный ответ, который ipatool не разобрал
    # («unexpected hex digit», «non-plist body», 403). Показываем не
    # техническую тарабарщину, а что человеку делать.
    throttled = any(m in low for m in (
        "unexpected hex digit", "failed to unmarshal", "non-plist body",
        "unexpected response from apple", "http 403", "(403)"))
    if throttled:
        human = (
            "Apple временно не пускает вход этим способом — так бывает после "
            "нескольких попыток подряд. Закрой SideKit, подожди 20-30 минут и "
            "войди ОДИН раз. Код придёт на другое устройство Apple (iPhone, iPad "
            "или Mac с этим же Apple ID), а не по SMS."
        )
    elif "something went wrong" in low:
        human = (
            "Apple не приняла вход. Проверь Apple ID и пароль — "
            "и если вводил код, запроси новый: старый мог устареть."
        )
    return {"ok": False, "error": human, "raw": combined,
            "at_code_step": bool(auth_code)}


# Вход идёт ФОНОВЫМ заданием, а окно опрашивает /api/login-progress. Иначе
# долгий первый вход SAP (ipatool: «may take a few minutes») упирался в таймаут
# самого окна — оно обрывало запрос (ConnectionAborted в журнале), и вход
# выглядел сломанным, хотя движок ещё молотил. Теперь запрос возвращается сразу.
_login_lock = threading.Lock()
_login_job = {"running": False, "done": False, "result": None, "id": 0}


def start_login(email: str, password: str, auth_code: str | None, force: bool) -> dict:
    with _login_lock:
        _login_job["id"] += 1
        jid = _login_job["id"]
        _login_job.update({"running": True, "done": False, "result": None})

    def work():
        try:
            r = ipatool_login(email, password, auth_code, force)
        except Exception as e:
            remember_error("вход в Apple ID", str(e)[:300])
            r = {"ok": False, "error": "Сбой при входе: " + str(e)[:200]}
        with _login_lock:
            if _login_job["id"] == jid:          # нас не вытеснил новый вход
                _login_job.update({"running": False, "done": True, "result": r})

    threading.Thread(target=work, daemon=True).start()
    return {"ok": True, "started": True}


def login_progress() -> dict:
    with _login_lock:
        if _login_job["done"]:
            return {"ok": True, "done": True, "result": _login_job["result"]}
        return {"ok": True, "done": False, "running": _login_job["running"]}


def ipatool_search(term: str, limit: int) -> dict:
    tool = active_ipatool()
    if not tool:
        return {"ok": False, "error": "ipatool не установлен"}
    cmd = [tool, "search", term, "--limit", str(limit), "--non-interactive", "--format", "json"] + ipatool_keychain_args()
    rc, out, err = run(cmd, timeout=60)
    results = []
    try:
        parsed = json.loads(out)
        results = parsed.get("apps", parsed) if isinstance(parsed, dict) else parsed
    except Exception:
        pass
    return {"ok": rc == 0, "results": results, "raw": out + err}


def _clean_python_traceback(raw: str) -> str | None:
    """The real message out of a pymobiledevice3 crash dump. Its tracebacks
    are drawn as a boxed table, so the useful line ("AppInstallError: ...")
    is buried under dozens of lines of framed source code - showing that raw
    in the interface tells the user nothing."""
    for line in reversed((raw or "").splitlines()):
        line = line.strip().strip("│").strip()
        if re.match(r"^[A-Za-z_]+(Error|Exception)\b.*:", line):
            return line
    return None


APPLE_ERROR_HINTS = (
    ("no such host", "Нет связи с Apple — интернет пропал на секунду. Попробуй ещё раз."),
    ("dial tcp", "Не получилось достучаться до Apple — проверь интернет и попробуй ещё раз."),
    ("timeout", "Apple не ответила вовремя. Попробуй ещё раз."),
    ("deadline exceeded", "Apple отвечала слишком медленно (сеть до Apple подвисла). "
                          "Попробуй ещё раз — обычно со второго раза проходит."),
    ("temporarily unavailable", "Apple сейчас не отдаёт это приложение: «временно недоступно». "
        "Так бывает с приложениями, которые убрали из App Store в нашем регионе — Apple не "
        "даёт их получить заново. SideKit пробует обойти это, скачивая без «покупки»; если и "
        "так не вышло — помочь может только файл .ipa."),
    ("failed to purchase", "Apple не дала получить это приложение (шаг «покупки» не прошёл). "
        "Обычно его убрали из App Store, и новым аккаунтам его уже не выдают."),
    ("app not found", "Этого приложения больше нет в каталоге App Store — Apple его не отдаёт."),
    ("license", "Apple не выдаёт это приложение: его убрали из каталога, а этот "
                "Apple ID его раньше не скачивал. Поможет только файл .ipa."),
    ("403", "Apple отказала в доступе. Попробуй ещё раз через минуту."),
    ("429", "Слишком часто обращались к Apple. Подожди пару минут."),
    ("invalid response", "Apple вернула невнятный ответ на это приложение. Обычно "
                         "это значит, что оно не привязано к ЭТОМУ Apple ID (под ним "
                         "не скачивалось — иконка могла прийти с бэкапа или другого "
                         "аккаунта), поэтому Apple его не отдаёт. Либо магазин временно "
                         "придушил после серии попыток — тогда подожди 20-30 минут. "
                         "Приложения, купленные этим аккаунтом, возвращаются нормально."),
)


def humanize_apple_error(raw: str) -> str:
    """Превращает ответ ipatool в понятную причину. «Неизвестная ошибка» -
    худший из возможных ответов: она заставляет гадать там, где причина уже
    написана, просто по-английски и в общем потоке."""
    low = (raw or "").lower()
    for marker, text in APPLE_ERROR_HINTS:
        if marker in low:
            return text
    return ""


def _extract_error_text(raw: str) -> str:
    """Pulls a clean, human-readable error line out of subprocess output
    instead of dumping raw text. This matters more now that some jobs run
    WITHOUT --non-interactive (to get a real progress percentage), so
    stdout also contains progress-bar redraw noise (carriage returns,
    block-drawing characters) that can bury the actual error message."""
    # ipatool часто печатает свою JSON-ошибку ВПРИТЫК к прогресс-бару, одной
    # строкой: `downloading 0% |...| {"level":"error","error":"..."}`. Сначала
    # выдёргиваем {...} с полем error из всего текста и читаем его — иначе
    # фильтр ниже выбросил бы эту строку (в ней есть % и |) и потерял ошибку,
    # оставив бесполезное «неизвестная ошибка». Берём ПОСЛЕДНюю такую (она
    # относится к последней попытке).
    err_json = ""
    for m in re.finditer(r'\{[^{}]*"error"\s*:\s*"[^"{}]*"[^{}]*\}', raw or ""):
        try:
            e = json.loads(m.group(0)).get("error")
            if e:
                err_json = str(e)
        except Exception:
            pass
    if err_json:
        return err_json
    for line in reversed((raw or "").splitlines()):
        line = line.strip()
        if line.lower().startswith("error:") or line.lower().startswith("error "):
            return line
    cleaned = [
        l.strip() for l in re.split(r"[\r\n]", raw or "")
        if l.strip() and "%" not in l and "|" not in l and "█" not in l
    ]
    text = "\n".join(cleaned).strip()
    return text[-800:] if text else "неизвестная ошибка"


_download_lock = threading.Lock()
_download_state = {
    "running": False, "bundle_id": None, "percent": 0,
    "downloaded": None, "total": None, "status": "idle",
    "path": None, "error": None, "raw": "", "paused": False,
}


def _apply_progress_line(line: str) -> None:
    m = re.search(r"(\d{1,3})\s*%", line)
    if not m:
        return
    percent = min(100, max(0, int(m.group(1))))
    # ipatool writes the pair as "(192/805 MB, 9.0 MB/s)" - the FIRST number
    # usually carries no unit of its own, it borrows the second one. Making
    # that unit optional is what stops the size readout from being wrong
    # (it used to only match the rare lines that did spell both units out,
    # so the UI could sit on a stale "723 kB / 805 MB" for a whole download).
    m2 = re.search(
        r"\(([\d.]+)\s*([KMGTkmgt]?i?B)?\s*/\s*([\d.]+)\s*([KMGTkmgt]?i?B)", line
    )
    with _download_lock:
        if not _download_state["running"]:
            return
        _download_state["percent"] = percent
        if m2:
            unit = m2.group(2) or m2.group(4)
            _download_state["downloaded"] = f"{m2.group(1)} {unit}"
            _download_state["total"] = f"{m2.group(3)} {m2.group(4)}"


# A phone knows things the App Store no longer admits to. Every installed
# app carries its own iTunesMetadata, including the numeric App Store item
# id it was installed from - which still works for downloading even after
# the app has been pulled from the store, as long as the Apple ID holds a
# license for it. That is the whole trick behind the fallback below.
_ITEM_ID_SCRIPT = r'''
import asyncio, inspect, json, plistlib, sys
from pymobiledevice3.lockdown import create_using_usbmux
from pymobiledevice3.services.installation_proxy import InstallationProxyService

async def main():
    bundle_id = sys.argv[1]
    udid = sys.argv[2] or None
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown
    proxy = InstallationProxyService(lockdown)
    result = proxy.lookup(options={
        "ReturnAttributes": ["CFBundleIdentifier", "iTunesMetadata"],
        "BundleIDs": [bundle_id],
    })
    if inspect.iscoroutine(result):
        result = await result
    metadata = (result.get(bundle_id) or {}).get("iTunesMetadata")
    if not metadata:
        print(json.dumps({"ok": False}))
        return
    parsed = plistlib.loads(bytes(metadata))
    print(json.dumps({"ok": True, "item_id": parsed.get("itemId"),
                      "name": parsed.get("itemName", "")}))

asyncio.run(main())
'''


def device_app_item_id(bundle_id: str, udid: str | None) -> int | None:
    """The App Store item id of an app as recorded on the connected device,
    or None if it isn't installed there / has no store metadata (e.g. it was
    sideloaded rather than installed from the App Store)."""
    rc, out, err = run(
        [PYTHON_EXE, "-W", "ignore", "-c", _ITEM_ID_SCRIPT, bundle_id, udid or ""],
        timeout=90,
    )
    for line in (out or "").splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            data = json.loads(line)
            if data.get("ok") and data.get("item_id"):
                iid = int(data["item_id"])
                _remember_item_id(bundle_id, iid)   # запомнить на будущее (для выгрузки без телефона)
                return iid
        except Exception:
            pass
    return None


# ---------------------------------------------------------------------------
# apps that vanished from the phone
#
# iOS removes apps on its own - offloading them for space, or dropping them
# outright once they're pulled from the App Store. What stays behind is the
# home-screen icon, so the phone still knows the app WAS there while
# installation_proxy no longer lists it. That difference is the list of
# "vanished" apps.
#
# Bringing one back needs its numeric App Store id, and there are three
# places to find it, in descending order of reliability:
#
#   1. SideKit's own record of apps it has seen installed on this phone
#      (exact, and works even for apps deleted from the store afterwards);
#   2. the App Store catalogue, by bundle id (works for anything still on
#      sale - the common case for apps iOS merely offloaded);
#   3. the user, typing the id in by hand (last resort for apps that are
#      both gone from the phone and gone from the store).
#
# Point 1 is why the record is kept at all: it is the insurance policy that
# makes a future disappearance recoverable with one click.
# ---------------------------------------------------------------------------

KNOWN_APPS_FILE = LOCK_DIR / "known_apps.json"
RESTORE_DIR = LOCK_DIR / "restore"

# Полка: тела приложений, скачанные у Apple. Тело одинаково для всех Apple ID
# (проверено на Почта Банке двух аккаунтов: отличается только лицензия), поэтому
# для следующего аккаунта ipatool/движок берут тело с полки и просят у Apple
# только лицензию — секунды вместо минуты. Читают папку из SIDEKIT_SHELF_DIR.
SHELF_DIR = LOCK_DIR / "shelf"
SHELF_MAX_BYTES = 15 * 1024 ** 3        # больше — убираем самое давнее
SHELF_MIN_FREE = 5 * 1024 ** 3          # диску оставляем не меньше
os.environ["SIDEKIT_SHELF_DIR"] = str(SHELF_DIR)


def prune_shelf() -> None:
    """Убирает с полки недокачанное и самое давнее, пока полка не влезет в
    предел и на диске не останется запаса."""
    try:
        if not SHELF_DIR.is_dir():
            return
        now = time.time()
        books = []
        for f in SHELF_DIR.iterdir():
            try:
                st = f.stat()
            except OSError:
                continue
            if f.name.endswith(".part"):
                if now - st.st_mtime > 3600:
                    f.unlink(missing_ok=True)
                continue
            if f.suffix == ".ipa":
                books.append((st.st_mtime, st.st_size, f))
        books.sort()
        total = sum(size for _, size, _ in books)
        free = shutil.disk_usage(str(SHELF_DIR)).free
        while books and (total > SHELF_MAX_BYTES or free < SHELF_MIN_FREE):
            _, size, f = books.pop(0)
            try:
                f.unlink()
                total -= size
                free += size
            except OSError:
                pass
    except Exception as e:
        remember_error("уборка полки", str(e))


_shelf_scan_cache: dict = {}


def _fairplay_encrypted(z, names) -> bool:
    """Оригинал из магазина Apple: главный файл программы зашифрован (cryptid=1).
    Переподписанные и расшифрованные сборки на полку не берём."""
    import plistlib, struct
    info = next((n for n in names if n.count("/") == 2 and n.endswith(".app/Info.plist")), None)
    if not info:
        return False
    exe = plistlib.loads(z.read(info)).get("CFBundleExecutable")
    if not exe:
        return False
    with z.open(info.rsplit("/", 1)[0] + "/" + exe) as f:
        data = f.read(65536)
    if len(data) < 32 or struct.unpack("<I", data[:4])[0] != 0xFEEDFACF:
        return False
    ncmds, off = struct.unpack("<I", data[16:20])[0], 32
    for _ in range(ncmds):
        if off + 20 > len(data):
            return False
        cmd, size = struct.unpack("<II", data[off:off + 8])
        if cmd in (0x21, 0x2C):
            return struct.unpack("<I", data[off + 16:off + 20])[0] == 1
        if size <= 0:
            return False
        off += size
    return False


def _shelf_key_of_ipa(path: Path) -> str:
    """Ключ полки для готового .ipa из магазина Apple или "" — если файл
    переподписан (не оригинал Apple) или без отметок версии."""
    import zipfile, plistlib
    st = path.stat()
    sig = (str(path), st.st_size, int(st.st_mtime))
    if sig in _shelf_scan_cache:
        return _shelf_scan_cache[sig]
    key = ""
    try:
        with zipfile.ZipFile(path) as z:
            names = z.namelist()
            resigned = any(n.count("/") == 2 and n.endswith(".app/embedded.mobileprovision")
                           for n in names)
            if not resigned and "iTunesMetadata.plist" in names and _fairplay_encrypted(z, names):
                md = plistlib.loads(z.read("iTunesMetadata.plist"))
                item, version = md.get("itemId"), md.get("softwareVersionExternalIdentifier")
                if item and version and str(item).isdigit() and str(version).isdigit():
                    key = "%s-%s-ios" % (item, version)
    except Exception:
        key = ""
    _shelf_scan_cache[sig] = key
    return key


def refresh_shelf_index() -> int:
    """Готовые .ipa из папок раздачи и выгрузок — тоже «книги» полки: движок
    берёт из них тело, а лицензию просит у Apple для своего аккаунта.
    Копий не делаем — пишем только адреса в shelf/external.json."""
    index = {}
    dirs = [Path(f["path"]) for f in share_folders() if f.get("path")]
    dirs += [DOWNLOADS_DIR, LOCK_DIR / "exported"]
    for d in dirs:
        try:
            names = os.listdir(d)
        except Exception:
            continue
        for n in names:
            if not n.lower().endswith(".ipa"):
                continue
            try:
                key = _shelf_key_of_ipa(d / n)
            except Exception:
                continue
            if key and key not in index:
                index[key] = str(d / n)
    try:
        SHELF_DIR.mkdir(parents=True, exist_ok=True)
        target = SHELF_DIR / "external.json"
        tmp = SHELF_DIR / "external.json.tmp"
        tmp.write_text(json.dumps(index, ensure_ascii=False, indent=0), encoding="utf-8")
        os.replace(tmp, target)
    except Exception as e:
        remember_error("список готовых .ipa для полки", str(e))
    return len(index)


def _shelf_janitor() -> None:
    while True:
        try:
            refresh_shelf_index()
        except Exception as e:
            remember_error("список готовых .ipa для полки", str(e))
        prune_shelf()
        time.sleep(600)
EXPORTED_DIR = LOCK_DIR / "exported"   # выгруженные .ipa, когда Рабочий стол закрыт TCC

# ---------------------------------------------------------------------------
# Скачивание через Apple Configurator («дырочка», найдена 26.08.2026).
# Старый вход в магазин Apple отдаёт 403 всем (ipatool, iMazing). Живой путь
# остался только у Apple Configurator — у него приватные права Apple, и он
# качает ПРАВИЛЬНЫЙ универсальный iPhone-.ipa. Триггерить скачивание из кода
# нельзя (нужен его entitled-процесс), поэтому качает человек в Configurator, а
# SideKit ловит готовый .ipa из его кэша и ставит на телефон.
# ---------------------------------------------------------------------------
CFG_GROUP = (Path.home() / "Library" / "Group Containers"
             / "K36BKF7T3D.group.com.apple.configurator")
CFG_MOBILEAPPS = CFG_GROUP / "Library" / "Caches" / "Assets" / "TemporaryItems" / "MobileApps"
CFG_PURCHASES_DB = (CFG_GROUP / "Library" / "Caches" / "Assets"
                    / "com.apple.configurator.purchases.cache" / "store.sqlite")
CATCH_DIR = LOCK_DIR / "configurator_catches"
_catch_seen: set = set()


def configurator_present() -> bool:
    """Установлен ли Configurator (по его групповому контейнеру)."""
    return CFG_GROUP.exists()


def configurator_purchases() -> list:
    """485 покупок пользователя из базы Configurator — каталог для восстановления.
    База наполняется, когда человек в Configurator вошёл и открыл «Add Apps»."""
    if not CFG_PURCHASES_DB.exists():
        return []
    try:
        import sqlite3
        con = sqlite3.connect("file:%s?mode=ro" % CFG_PURCHASES_DB, uri=True, timeout=3)
        rows = con.execute(
            "SELECT ZNAME, ZADAMID, ZBUNDLEID, ZDOWNLOADASSETSIZE, ZIPHONECOMPATIBLE, "
            "ZBUNDLESHORTVERSIONSTRING FROM ZMOBILEAPP ORDER BY ZNAME COLLATE NOCASE").fetchall()
        con.close()
    except Exception:
        return []
    out = []
    for name, adam, bundle, size, iphone, ver in rows:
        out.append({"name": name or bundle or "", "item_id": adam,
                    "bundle_id": bundle or "", "size": size or 0,
                    "iphone": bool(iphone), "version": ver or ""})
    return out


def _configurator_ipa_candidates() -> list:
    """Свежие .ipa в кэше Configurator (готовые именованные файлы)."""
    cands = []
    try:
        for p in CFG_MOBILEAPPS.glob("*/*/*.ipa"):
            cands.append(p)
    except Exception:
        pass
    # запасной путь: временная папка загрузчика App Store
    try:
        import glob as _glob
        for s in _glob.glob("/private/var/folders/*/*/C/com.apple.AppStore/*/pre-thinned*.ipa"):
            cands.append(Path(s))
    except Exception:
        pass
    return cands


def grab_configurator_downloads() -> list:
    """Забирает свежескачанные Configurator'ом .ipa в свою папку. Возвращает
    список только что пойманных (bundle_id, name, path)."""
    caught = []
    CATCH_DIR.mkdir(parents=True, exist_ok=True)
    for src in _configurator_ipa_candidates():
        try:
            key = str(src)
            if key in _catch_seen:
                continue
            st = src.stat()
            if st.st_size < 500_000:       # ещё качается
                continue
            _catch_seen.add(key)
            identity = _read_ipa_identity(src) or {}
            bundle = identity.get("bundle_id") or ""
            # имя файла по приложению, а не по временному имени Configurator
            base = (identity.get("name") or src.stem)
            dst = CATCH_DIR / (re.sub(r"[/\\]", "_", base) + ".ipa")
            shutil.copy2(src, dst)
            caught.append({"bundle_id": bundle, "name": base, "path": str(dst),
                           "item_id": identity.get("item_id"),
                           "size": st.st_size, "at": time.time()})
        except Exception:
            continue
    return caught


def configurator_catches() -> list:
    """Всё, что SideKit уже поймал из Configurator и держит наготове."""
    out = []
    if not CATCH_DIR.exists():
        return out
    for p in sorted(CATCH_DIR.glob("*.ipa"), key=lambda x: x.stat().st_mtime, reverse=True):
        identity = _read_ipa_identity(p) or {}
        out.append({"path": str(p), "name": identity.get("name") or p.stem,
                    "bundle_id": identity.get("bundle_id") or "",
                    "item_id": identity.get("item_id"),
                    "size": p.stat().st_size, "at": p.stat().st_mtime})
    return out


def _configurator_watch_loop():
    """Фоновый ловец: раз в 2 c проверяет кэш Configurator и забирает свежие .ipa."""
    global _configurator_last_catch
    if not IS_MAC:
        return
    while True:
        try:
            new = grab_configurator_downloads()
            if new:
                _configurator_last_catch = {"at": time.time(), "items": new}
        except Exception:
            pass
        time.sleep(2)


_configurator_last_catch = None


# ---------------------------------------------------------------------------
# Почтальон .ipa (идея Динара 30.08.2026): один Мак качает .ipa (iMazing/
# Configurator), а другие компьютеры семьи забирают файл через общий сервер и
# ставят на свои телефоны. Скачивание — только там, где работает; установка —
# где угодно. Сервер тот же, что держит общую базу (VPS), транзит с авто-уборкой.
# ---------------------------------------------------------------------------
RELAY_URL = "http://95.105.28.35:8900"
RELAY_TOKEN = "7_aR8EoQKVYR-Ok6QpS_QVAvPk5zz5iTrJA9hhPEQFg"
RECEIVED_DIR = LOCK_DIR / "received_ipa"


def machine_id() -> str:
    """Короткое имя этой машины для адресации посылок."""
    import socket as _s
    host = re.sub(r"[^a-z0-9]", "", _s.gethostname().lower())[:12] or "pc"
    return ("win-" if IS_WINDOWS else "mac-") + host


def _relay_req(path: str, method: str = "GET", data=None, headers=None, timeout=60):
    import urllib.request
    h = {"X-Token": RELAY_TOKEN}
    if headers:
        h.update(headers)
    req = urllib.request.Request(RELAY_URL + path, data=data, method=method, headers=h)
    return urllib.request.urlopen(req, timeout=timeout)


# ---------------------------------------------------------------------------
# Рубильник: каждая копия отмечается на сервере-рубильнике (отдельная служба,
# порт 8901) и узнаёт, не забанена ли она. Сбой связи НЕ блокирует (fail-open):
# держим последний известный вердикт, чтобы сбой сервера не запер своих.
# ---------------------------------------------------------------------------
GUARD_URL = os.environ.get("SIDEKIT_GUARD_URL", "http://95.105.28.35:8901")
INSTALL_ID_FILE = LOCK_DIR / "install_id"
ACCESS_CACHE_FILE = LOCK_DIR / "access.json"
_access = {"allowed": True, "banned": False, "reason": "", "checked": 0}


def install_id() -> str:
    """Стойкий уникальный номер этой установки (для рубильника). Отличает даже
    машины с одинаковым именем; переживает перезапуски."""
    try:
        if INSTALL_ID_FILE.exists():
            v = INSTALL_ID_FILE.read_text(encoding="utf-8").strip()
            if v:
                return v
    except Exception:
        pass
    import uuid
    v = machine_id() + "-" + uuid.uuid4().hex[:12]
    try:
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        INSTALL_ID_FILE.write_text(v, encoding="utf-8")
    except Exception:
        pass
    return v


def _load_access_cache() -> None:
    try:
        d = json.loads(ACCESS_CACHE_FILE.read_text(encoding="utf-8"))
        _access.update({"allowed": bool(d.get("allowed", True)),
                        "banned": bool(d.get("banned", False)),
                        "reason": str(d.get("reason", "")),
                        "checked": int(d.get("checked", 0))})
    except Exception:
        pass


def _save_access_cache() -> None:
    try:
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        ACCESS_CACHE_FILE.write_text(json.dumps({
            "allowed": _access["allowed"], "banned": _access["banned"],
            "reason": _access["reason"], "checked": _access["checked"]}),
            encoding="utf-8")
    except Exception:
        pass


def guard_register() -> None:
    """Отмечается на рубильнике и обновляет вердикт доступа. Тихо переживает
    любой сбой связи, оставляя прошлый вердикт (fail-open)."""
    import urllib.request, socket as _s
    try:
        st = _read_login_state()
    except Exception:
        st = {}
    payload = json.dumps({
        "install_id": install_id(),
        "machine_id": machine_id(),
        "host": (_s.gethostname() or "")[:64],
        "platform": "windows" if IS_WINDOWS else ("mac" if IS_MAC else "other"),
        "version": SERVER_VERSION,
        "apple_id": st.get("email", ""),
    }).encode("utf-8")
    try:
        req = urllib.request.Request(GUARD_URL + "/reg", data=payload, method="POST",
                                     headers={"X-Token": RELAY_TOKEN,
                                              "Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=15) as r:
            d = json.loads(r.read().decode("utf-8"))
        if d.get("ok"):
            allowed = bool(d.get("allowed", True))
            _access.update({"allowed": allowed, "banned": bool(d.get("banned", False)),
                            "reason": "" if allowed else "Доступ к SideKit закрыт администратором.",
                            "checked": int(time.time())})
            _save_access_cache()
    except Exception:
        pass                                # fail-open


def access_allowed() -> bool:
    return bool(_access.get("allowed", True))


def access_block_payload() -> dict:
    return {"ok": False, "blocked": True,
            "error": _access.get("reason") or "Доступ к SideKit закрыт администратором."}


_load_access_cache()

# Действия, которые рубильник закрывает у забаненной машины. Остальное
# (статус, диагностика, выход) остаётся доступным, чтобы приложение могло
# показать, что доступ закрыт, и его можно было проверить.
_GUARDED_PATHS = {"/api/download", "/api/install", "/api/relay-install",
                  "/api/relay-send", "/api/restore", "/api/sign", "/api/share-start"}


def relay_send(ipa_path: str, name: str, bundle: str, target: str = "all") -> dict:
    """Отправляет .ipa на общий сервер, потоком (файлы большие)."""
    import base64
    p = Path(ipa_path)
    if not p.exists():
        return {"ok": False, "error": "файл не найден"}
    size = p.stat().st_size
    try:
        with open(p, "rb") as fh:
            r = _relay_req("/ipa", "POST", data=fh, headers={
                "Content-Length": str(size), "Content-Type": "application/octet-stream",
                "X-Name": base64.b64encode((name or p.stem).encode("utf-8")).decode(),
                "X-Bundle": bundle or "", "X-Target": target or "all",
                "X-From": machine_id()}, timeout=1200)
            return json.loads(r.read().decode("utf-8"))
    except Exception as e:
        return {"ok": False, "error": humanize_apple_error(str(e)) or str(e)[:150]}


def relay_list() -> list:
    """Посылки .ipa, ждущие эту машину (и общие)."""
    import base64
    try:
        r = _relay_req("/ipa/list?target=" + machine_id(), timeout=20)
        items = json.loads(r.read().decode("utf-8")).get("items", [])
    except Exception:
        return []
    out = []
    for it in items:
        nm = it.get("name", "")
        try:
            nm = base64.b64decode(nm).decode("utf-8")
        except Exception:
            pass
        out.append({"id": it.get("id"), "name": nm, "bundle": it.get("bundle", ""),
                    "from": it.get("from", ""), "size": it.get("size", 0)})
    return out


def relay_fetch(iid: str) -> str | None:
    """Скачивает посылку в свою папку, возвращает путь к .ipa."""
    RECEIVED_DIR.mkdir(parents=True, exist_ok=True)
    dst = RECEIVED_DIR / (re.sub(r"[^A-Za-z0-9]", "", iid) + ".ipa")
    try:
        r = _relay_req("/ipa/get?id=" + iid, timeout=1200)
        with open(dst, "wb") as fh:
            while True:
                chunk = r.read(1024 * 256)
                if not chunk:
                    break
                fh.write(chunk)
        return str(dst)
    except Exception:
        return None


def relay_done(iid: str) -> None:
    try:
        _relay_req("/ipa/done?id=" + iid, "POST", data=b"", timeout=20).read()
    except Exception:
        pass


# Home-screen entries that aren't apps: folders and web clips are identified
# by a bare 32-character hex string rather than a bundle id.
HEX_ID = re.compile(r"[0-9A-F]{32}")


def load_known_apps() -> dict:
    try:
        return json.loads(KNOWN_APPS_FILE.read_text(encoding="utf-8"))
    except Exception:
        return {}


def save_known_apps(data: dict) -> None:
    try:
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        KNOWN_APPS_FILE.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass


def _remember_item_id(bundle_id: str, item_id: int, name: str | None = None) -> None:
    """Запоминает числовой App Store ID приложения. Тогда выгрузка/возврат
    делистнутого приложения работает потом даже без подключённого телефона -
    ID уже в памяти SideKit, не надо каждый раз читать его с устройства."""
    if not bundle_id or not item_id:
        return
    try:
        known = load_known_apps()
        entry = known.get(bundle_id, {})
        entry["item_id"] = int(item_id)
        if name and not entry.get("name"):
            entry["name"] = name
        known[bundle_id] = entry
        save_known_apps(known)
    except Exception:
        pass


def _known_item_id(bundle_id: str) -> int | None:
    try:
        v = (load_known_apps().get(bundle_id) or {}).get("item_id")
        return int(v) if v else None
    except Exception:
        return None


_METADATA_SCRIPT = r'''
import asyncio, inspect, json, plistlib, sys
from pymobiledevice3.lockdown import create_using_usbmux
from pymobiledevice3.services.installation_proxy import InstallationProxyService

async def main():
    udid = sys.argv[1] or None
    bundle_ids = json.loads(sys.stdin.read())
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown
    proxy = InstallationProxyService(lockdown)
    result = proxy.lookup(options={
        "ReturnAttributes": ["CFBundleIdentifier", "iTunesMetadata"],
        "BundleIDs": bundle_ids,
    })
    if inspect.iscoroutine(result):
        result = await result
    out = {}
    for bundle_id, info in (result or {}).items():
        metadata = (info or {}).get("iTunesMetadata")
        if not metadata:
            continue
        try:
            parsed = plistlib.loads(bytes(metadata))
        except Exception:
            continue
        if parsed.get("itemId"):
            out[bundle_id] = {
                "item_id": int(parsed["itemId"]),
                "name": parsed.get("itemName", ""),
                "version": parsed.get("bundleShortVersionString", ""),
            }
    print(json.dumps(out, ensure_ascii=False))

asyncio.run(main())
'''

_VANISHED_SCRIPT = r'''
import asyncio, inspect, json, sys
from pymobiledevice3.lockdown import create_using_usbmux
from pymobiledevice3.services.installation_proxy import InstallationProxyService
from pymobiledevice3.services.springboard import SpringBoardServicesService

def walk(node, found):
    if isinstance(node, dict):
        bundle_id = node.get("bundleIdentifier") or node.get("displayIdentifier")
        if bundle_id:
            found.append(bundle_id)
        for value in node.values():
            walk(value, found)
    elif isinstance(node, list):
        for value in node:
            walk(value, found)

async def main():
    udid = sys.argv[1] or None
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown

    proxy = InstallationProxyService(lockdown)
    apps = proxy.get_apps(application_type="Any", calculate_sizes=False)
    if inspect.iscoroutine(apps):
        apps = await apps

    springboard = SpringBoardServicesService(lockdown)
    state = springboard.get_icon_state()
    if inspect.iscoroutine(state):
        state = await state
    icons = []
    walk(state, icons)

    print(json.dumps({"installed": list(apps.keys()), "icons": icons}))

asyncio.run(main())
'''


def _run_device_script(script: str, udid: str | None, stdin_payload: str | None = None,
                       timeout: int = 180, extra_args: list | None = None):
    """Runs one of the pymobiledevice3 helper scripts and returns its parsed
    JSON output, or None. The device libraries are async and noisy on
    shutdown, so they live in a subprocess rather than in this server."""
    try:
        _rc, stdout, _err, timed_out = _run_bounded(
            [PYTHON_EXE, "-W", "ignore", "-c", script, udid or ""] + (extra_args or []),
            timeout, stdin_payload)
    except Exception:
        return None
    if timed_out:
        return None
    for line in (stdout or "").splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                return json.loads(line)
            except Exception:
                continue
    return None


# Not every app on an iPhone came from the App Store. Anything installed
# from an .ipa - re-signed banking apps and the like - has no App Store id at
# all, so Apple will never hand it back no matter what is typed in. The only
# way home for those is the .ipa file itself, and the ones this user has are
# already sitting in their download folders. So: index those files by bundle
# id, and a vanished app that matches one can be reinstalled straight from
# disk.
IPA_SEARCH_DIRS = [
    Path.home() / "Downloads",
    Path.home() / "Desktop",
    Path.home() / "Documents",
]

_local_ipa_cache = {"time": 0.0, "index": {}, "blocked": False}


def _read_ipa_identity(path: Path) -> dict | None:
    import plistlib
    import zipfile
    metadata = {}
    try:
        with zipfile.ZipFile(path) as archive:
            names = archive.namelist()
            name = next(
                (n for n in names
                 if re.fullmatch(r"Payload/[^/]+\.app/Info\.plist", n)), None
            )
            if not name:
                return None
            info = plistlib.loads(archive.read(name))
            # An .ipa that came from the App Store carries its store id and
            # the account that bought it. Both matter: the id makes the app
            # recoverable from Apple on any phone, and the buying account
            # decides where the file will actually run (FairPlay ties it to
            # that Apple ID).
            if "iTunesMetadata.plist" in names:
                try:
                    metadata = plistlib.loads(archive.read("iTunesMetadata.plist"))
                except Exception:
                    metadata = {}
    except Exception:
        return None
    bundle_id = info.get("CFBundleIdentifier")
    if not bundle_id:
        return None
    account = (metadata.get("com.apple.iTunesStore.downloadInfo") or {}).get("accountInfo") or {}
    return {
        "bundle_id": bundle_id,
        "name": (info.get("CFBundleDisplayName") or info.get("CFBundleName")
                 or metadata.get("itemName") or bundle_id),
        "version": info.get("CFBundleShortVersionString", ""),
        "path": str(path),
        "item_id": int(metadata["itemId"]) if metadata.get("itemId") else None,
        "bought_by": account.get("AppleID"),
    }


def index_local_ipas(force: bool = False) -> dict:
    """Everything SideKit can find on disk, keyed by bundle id. Cached for a
    minute: opening every .ipa means reading a zip header out of files that
    are hundreds of megabytes each.

    Also reports whether macOS blocked the search outright - a scan that
    finds nothing because it isn't allowed to look must not be presented as
    "you have no files"."""
    now = time.time()
    if not force and now - _local_ipa_cache["time"] < 60:
        return _local_ipa_cache

    index: dict = {}
    blocked = False
    for directory in IPA_SEARCH_DIRS:
        # Explicit listing first: Path.glob() swallows permission errors and
        # just yields nothing, which reads exactly like "no files here" -
        # the difference that matters is whether macOS refused to let us look.
        try:
            subdirs = [d for d in os.listdir(directory)]
        except PermissionError:
            blocked = True
            continue
        except Exception:
            continue
        try:
            candidates = list(directory.glob("*.ipa"))
            for sub in subdirs:
                child = directory / sub
                if not child.is_dir():
                    continue
                try:
                    os.listdir(child)
                except PermissionError:
                    blocked = True
                    continue
                except Exception:
                    continue
                candidates += list(child.glob("*.ipa"))
        except Exception:
            continue
        for path in candidates:
            identity = _read_ipa_identity(path)
            if identity is None:
                # Unreadable because macOS says so, rather than because the
                # file is broken - worth telling the user about.
                try:
                    with open(path, "rb") as f:
                        f.read(1)
                except PermissionError:
                    blocked = True
                except Exception:
                    pass
                continue
            existing = index.get(identity["bundle_id"])
            if not existing or identity["version"] > existing["version"]:
                index[identity["bundle_id"]] = identity

    # Every store id found in a file is worth keeping: it makes that app
    # recoverable from Apple later, on this phone or any other, even if the
    # file itself is deleted or turns out to be tied to someone else's
    # Apple ID.
    learned = {b: i for b, i in index.items() if i.get("item_id")}
    if learned:
        known = load_known_apps()
        changed = False
        for bundle_id, identity in learned.items():
            entry = known.get(bundle_id, {})
            if entry.get("item_id") != identity["item_id"]:
                entry["item_id"] = identity["item_id"]
                entry.setdefault("name", identity["name"])
                entry.setdefault("source", "local-ipa")
                known[bundle_id] = entry
                changed = True
        if changed:
            save_known_apps(known)

    _local_ipa_cache.update({"time": now, "index": index, "blocked": blocked})
    return _local_ipa_cache


# Same as _METADATA_SCRIPT, but it decides for itself what to look at: every
# user-installed app on the phone. That matters because the record has to be
# taken the moment a phone is plugged in, before the user goes anywhere in
# the interface - an app whose id was never recorded while it was installed
# is unrecoverable once it disappears.
_ALL_METADATA_SCRIPT = r'''
import asyncio, inspect, json, plistlib, sys
from pymobiledevice3.lockdown import create_using_usbmux
from pymobiledevice3.services.installation_proxy import InstallationProxyService

async def main():
    udid = sys.argv[1] or None
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown
    proxy = InstallationProxyService(lockdown)
    apps = proxy.get_apps(application_type="User", calculate_sizes=False)
    if inspect.iscoroutine(apps):
        apps = await apps
    bundle_ids = list(apps.keys())
    result = proxy.lookup(options={
        "ReturnAttributes": ["CFBundleIdentifier", "iTunesMetadata"],
        "BundleIDs": bundle_ids,
    })
    if inspect.iscoroutine(result):
        result = await result
    out = {}
    for bundle_id, info in (result or {}).items():
        metadata = (info or {}).get("iTunesMetadata")
        if not metadata:
            continue
        try:
            parsed = plistlib.loads(bytes(metadata))
        except Exception:
            continue
        if parsed.get("itemId"):
            out[bundle_id] = {
                "item_id": int(parsed["itemId"]),
                "name": parsed.get("itemName", ""),
                "version": parsed.get("bundleShortVersionString", ""),
            }
    print(json.dumps(out, ensure_ascii=False))

asyncio.run(main())
'''

_remember_lock = threading.Lock()
_remember_running = False


def remember_installed_apps(bundle_ids: list | None, udid: str | None) -> None:
    """Records the App Store id of everything installed right now, in the
    background. This is the insurance policy: once an app disappears, its id
    can no longer be read from the phone, and for apps also pulled from the
    store there is nowhere else to get it.

    Pass None for bundle_ids to have it sweep every user app on the phone."""
    global _remember_running
    with _remember_lock:
        if _remember_running:
            return
        _remember_running = True

    def job():
        global _remember_running
        try:
            if bundle_ids is None:
                found = _run_device_script(_ALL_METADATA_SCRIPT, udid, timeout=240) or {}
            else:
                found = _run_device_script(
                    _METADATA_SCRIPT, udid, json.dumps(bundle_ids), timeout=180
                ) or {}
            if found:
                known = load_known_apps()
                for bundle_id, info in found.items():
                    entry = known.get(bundle_id, {})
                    entry.update(info)
                    entry["last_seen"] = time.strftime("%Y-%m-%d")
                    # Which phones this app has been seen on. That is what
                    # later separates "this phone's own history" from apps
                    # belonging to someone else's device.
                    if udid:
                        seen = entry.get("seen_on") or []
                        if udid not in seen:
                            seen.append(udid)
                        entry["seen_on"] = seen
                    known[bundle_id] = entry
                save_known_apps(known)
        except Exception:
            pass
        finally:
            with _remember_lock:
                _remember_running = False

    threading.Thread(target=job, daemon=True).start()


def catalogue_lookup(bundle_id: str) -> dict | None:
    """The app's entry in the public App Store catalogue, or None if it has
    been pulled from sale. Tries the Russian storefront first - most of this
    phone's apps are Russian - then the US one."""
    for country in ("ru", "us"):
        try:
            req = urllib.request.Request(
                f"https://itunes.apple.com/lookup?bundleId={bundle_id}&country={country}",
                headers={"User-Agent": USER_AGENT},
            )
            with urllib.request.urlopen(req, timeout=10) as response:
                data = json.load(response)
            if data.get("resultCount"):
                entry = data["results"][0]
                return {"item_id": int(entry["trackId"]), "name": entry.get("trackName", "")}
        except Exception:
            continue
    return None


def list_vanished_apps(udid: str | None, include_others: bool = False) -> dict:
    """Apps that are gone from this phone but can be put back: ones whose
    home-screen icon is still there, plus ones SideKit has seen installed on
    THIS phone before. Apps known only from other phones are counted but shown
    only on request - they are usually installable only by the account that
    owns them, so they belong behind a click rather than in the main list."""
    data = _run_device_script(_VANISHED_SCRIPT, udid, timeout=180)
    if not data:
        return {"ok": False, "error": "Не удалось прочитать список приложений с iPhone.", "apps": []}

    installed = set(data.get("installed", []))
    icons = list(dict.fromkeys(data.get("icons", [])))
    vanished = [
        b for b in icons
        if b not in installed
        and not b.startswith("com.apple.")
        and not HEX_ID.fullmatch(b)
    ]

    # Index files FIRST: any store id found inside one is written into the
    # known-apps record, and reading that record before the scan would miss
    # exactly those ids for a whole refresh.
    local = index_local_ipas()
    local_index = local["index"]

    known = load_known_apps()
    # Catalogue lookups are one HTTP request each and independent, so run a
    # handful at a time instead of a minute of strict single file.
    unknown = [b for b in vanished if b not in known or not known[b].get("item_id")]
    if unknown:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=8) as pool:
            for bundle_id, found in zip(unknown, pool.map(catalogue_lookup, unknown)):
                if found:
                    entry = known.get(bundle_id, {})
                    entry.update(found)
                    entry["source"] = "catalogue"
                    known[bundle_id] = entry
        save_known_apps(known)

    # Apps whose icon was deleted along with the app leave no trace on the
    # phone at all - nothing to compare against. But SideKit may still know
    # their store id from another phone or from a file on disk, and that is
    # enough to put them back. They belong in a separate group: they didn't
    # vanish from THIS phone, they're simply available for it.
    candidates = [
        bundle_id for bundle_id, entry in known.items()
        if entry.get("item_id")
        and bundle_id not in installed
        and bundle_id not in vanished
    ]

    # What belongs in this list is THIS phone's own history - apps SideKit has
    # seen installed here before and that are gone now. Everything else in the
    # memory came from other phones in the family and is just noise.
    #
    # An Apple licence can't be used to tell those apart: nearly all of these
    # apps are free, and Apple hands a licence to any account that asks, so
    # every app checks out as "available" no matter whose it was.
    library = [b for b in candidates if udid and udid in (known[b].get("seen_on") or [])]
    others = [b for b in candidates if b not in library]

    apps = []
    for bundle_id in vanished + library + (others if include_others else []):
        entry = known.get(bundle_id, {})
        local_file = local_index.get(bundle_id)
        apps.append({
            "bundle_id": bundle_id,
            "name": entry.get("name") or (local_file or {}).get("name") or bundle_id,
            "item_id": entry.get("item_id"),
            "version": entry.get("version", ""),
            "known_from": entry.get("source", "device" if entry.get("last_seen") else None),
            "local_ipa": local_file,
            "group": ("vanished" if bundle_id in vanished
                      else "library" if bundle_id in library else "other"),
        })
    # Recoverable first: App Store id, then a file on disk, then the rest.
    apps.sort(key=lambda a: (a["item_id"] is None and not a["local_ipa"],
                             a["item_id"] is None, a["name"].lower()))
    return {"ok": True, "apps": apps, "files_blocked": local["blocked"],
            "local_files": len(local_index),
            "vanished_count": len(vanished), "library_count": len(library),
            "others_count": len(others)}


# ---------------------------------------------------------------------------
# one-click restore: download the .ipa, install it, clean up
# ---------------------------------------------------------------------------

_restore_lock = threading.Lock()
_restore_state = {
    "running": False, "bundle_id": None, "name": None,
    "stage": "idle", "percent": 0, "error": None,
}


def get_restore_progress() -> dict:
    with _restore_lock:
        state = dict(_restore_state)
    # While downloading/installing, the real percentage lives in the job
    # states those steps already maintain.
    if state["stage"] == "download":
        download = get_download_progress()
        state["percent"] = download.get("percent", 0)
        state["paused"] = download.get("paused", False)
        state["downloaded"] = download.get("downloaded")
        state["total"] = download.get("total")
    elif state["stage"] == "install":
        state["percent"] = get_install_progress().get("percent", 0)
    return state


def _set_restore(**changes) -> None:
    with _restore_lock:
        _restore_state.update(changes)


_DISK_SPACE_SCRIPT = r'''
import asyncio, inspect, json, sys
from pymobiledevice3.lockdown import create_using_usbmux

async def main():
    udid = sys.argv[1] or None
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown
    info = lockdown.get_value(domain="com.apple.disk_usage")
    if inspect.iscoroutine(info):
        info = await info
    print(json.dumps({
        "free": int(info.get("AmountDataAvailable") or 0),
        "total": int(info.get("TotalDataCapacity") or 0),
        "name": lockdown.short_info.get("DeviceName", "iPhone"),
    }))

asyncio.run(main())
'''

# iOS copies the .ipa onto the phone and then unpacks it, so it needs room
# for both at once - well over the file's own size. When it runs out, the
# error it returns is "PackageExtractionFailed: Could not extract archive",
# which says nothing about storage and sends people hunting for the wrong
# problem entirely.
SPACE_MULTIPLIER = 2.2


def check_free_space(ipa_path: Path, udid: str | None) -> str | None:
    try:
        size = ipa_path.stat().st_size
    except Exception:
        return None
    info = _run_device_script(_DISK_SPACE_SCRIPT, udid, timeout=60)
    if not info or not info.get("free"):
        return None

    needed = int(size * SPACE_MULTIPLIER)
    if info["free"] >= needed:
        return None

    gb = lambda value: f"{value / 1024 ** 3:.1f} ГБ".replace(".", ",")
    return (
        f"На телефоне «{info.get('name', 'iPhone')}» не хватает места.\n\n"
        f"Свободно: {gb(info['free'])}, а для установки нужно примерно "
        f"{gb(needed)} — iOS сначала копирует приложение на телефон, "
        f"а потом распаковывает, и на это время ей нужно место под обе копии.\n\n"
        "Освободи место на телефоне и нажми «Вернуть» ещё раз."
    )


def check_ios_compatibility(ipa_path: Path, udid: str | None) -> str | None:
    """None if the app can run on that phone, otherwise the reason. iOS
    refuses an app built for a newer system, and the refusal arrives as a
    stalled install rather than a clear message - so it is worth knowing
    before a single byte is pushed over the cable."""
    import plistlib
    import zipfile
    try:
        with zipfile.ZipFile(ipa_path) as archive:
            name = next(
                (n for n in archive.namelist()
                 if re.fullmatch(r"Payload/[^/]+\.app/Info\.plist", n)), None
            )
            if not name:
                return None
            needed = plistlib.loads(archive.read(name)).get("MinimumOSVersion")
    except Exception:
        return None
    if not needed:
        return None

    devices = list_devices().get("devices", [])
    device = next((d for d in devices if not udid or d.get("udid") == udid), None)
    have = (device or {}).get("ios")
    if not have or have == "?":
        return None

    def as_tuple(version: str) -> tuple:
        return tuple(int(part) for part in re.findall(r"\d+", version)[:3])

    try:
        if as_tuple(needed) > as_tuple(have):
            return (
                f"Приложению нужна iOS {needed}, а на телефоне "
                f"«{device.get('name', 'iPhone')}» стоит iOS {have}.\n\n"
                "Обнови iOS на телефоне — иначе установка просто зависнет."
            )
    except Exception:
        return None
    return None


def _run_restore_job(tool: str, bundle_id: str, item_id: int, name: str,
                     udid: str | None = None) -> None:
    # Downloaded into SideKit's own folder on purpose: macOS blocks this
    # process from reading ~/Desktop and ~/Downloads without an explicit
    # grant, and a restore must not depend on the user having given one.
    RESTORE_DIR.mkdir(parents=True, exist_ok=True)
    out_path = RESTORE_DIR / f"{bundle_id}.ipa"

    _set_restore(stage="download", percent=0)
    with _download_lock:
        _download_state.update({
            "running": True, "bundle_id": bundle_id, "percent": 0,
            "downloaded": None, "total": None, "status": "running",
            "path": str(out_path), "error": None, "raw": "",
        })
    try:
        rc, raw = _stream_ipatool_download(
            [tool, "download", "-i", str(item_id), "-o", str(out_path),
             "--format", "json", "--purchase"] + ipatool_keychain_args()
        )
    except Exception as e:
        with _download_lock:
            _download_state.update({"running": False, "status": "error", "error": str(e)})
        remember_error("установка удалённого (скачивание)", str(e))
        _set_restore(running=False, stage="error", error=f"Не удалось скачать: {e}")
        return

    if _download_cancelled:
        out_path.unlink(missing_ok=True)
        with _download_lock:
            _download_state.update({"running": False, "status": "cancelled", "paused": False})
        _set_restore(running=False, stage="cancelled", error=None)
        return

    ok = _download_succeeded(rc, raw, out_path)

    # Покупка не прошла («временно недоступно» / «failed to purchase») — часто
    # это уже купленное приложение, которое Apple не даёт «купить» заново.
    # Пробуем отдать его без --purchase (то же, что в выгрузке .ipa).
    if (not ok and not _download_cancelled
            and re.search(r"temporarily unavailable|failed to purchase", raw, re.I)):
        with _download_lock:
            _download_state.update({"percent": 0, "downloaded": None, "total": None})
        try:
            rc, np_raw = _stream_ipatool_download(
                [tool, "download", "-i", str(item_id), "-o", str(out_path),
                 "--format", "json"] + ipatool_keychain_args()
            )
            raw = raw + "\n[без покупки]\n" + np_raw
            ok = _download_succeeded(rc, np_raw, out_path)
        except Exception as e:
            raw = raw + f"\nповтор без покупки не удался: {e}"

    with _download_lock:
        _download_state.update({
            "running": False, "status": "done" if ok else "error",
            "error": None if ok else (humanize_apple_error(raw) or _extract_error_text(raw)),
            "raw": raw,
        })
    if not ok:
        message = humanize_apple_error(raw) or _extract_error_text(raw)
        if "license" in message.lower():
            message = (
                "У этого Apple ID нет лицензии на приложение — оно ни разу не "
                "скачивалось под этим аккаунтом, поэтому Apple его не отдаёт."
            )
        remember_error("установка удалённого (скачивание)", message or raw)
        _set_restore(running=False, stage="error", error=message)
        out_path.unlink(missing_ok=True)
        return

    # Both checks happen with the file already downloaded but before a byte
    # goes over the cable, and the file is KEPT when they fail: the download
    # was fine, so making the user wait through it again to retry would be
    # punishing them for the phone's state.
    problem = check_ios_compatibility(out_path, udid) or check_free_space(out_path, udid)
    if problem:
        _set_restore(running=False, stage="error",
                     error=problem + f"\n\nСкачанный файл сохранён: {out_path}")
        return

    _set_restore(stage="install", percent=0)
    # _run_install_job is normally started via install_ipa(), which is what
    # marks the job as running - and the progress parser ignores lines while
    # it isn't. Calling the worker directly means setting that up here.
    with _install_lock:
        _install_state.update({
            "running": True, "percent": 0, "status": "running", "error": None, "raw": "",
        })
    # The udid matters: with two phones plugged in, an install with no target
    # lands on whichever one the library picks first - which is how an app
    # can be "installed" onto the wrong device, or onto none at all.
    _run_install_job(str(out_path), udid)
    install = get_install_progress()

    if install.get("status") == "done":
        out_path.unlink(missing_ok=True)
        _set_restore(running=False, stage="done", percent=100, error=None)
    elif install.get("status") == "cancelled":
        out_path.unlink(missing_ok=True)
        _set_restore(running=False, stage="cancelled", error=None)
    else:
        # Keep the file after a failed install - it took minutes to fetch and
        # the next attempt can use it straight from disk.
        error = install.get("error") or "Установка не удалась"
        if "extract" in error.lower() or "PackageExtractionFailed" in error:
            error = (
                "iPhone не смог распаковать приложение.\n\n"
                "Почти всегда это нехватка места на телефоне: iOS нужно место "
                "и под сам файл, и под распакованное приложение. Освободи "
                "несколько гигабайт и попробуй снова."
            )
        remember_error("установка удалённого (на iPhone)", error)
        _set_restore(running=False, stage="error",
                     error=error + f"\n\nСкачанный файл сохранён: {out_path}")


def restore_app(bundle_id: str, item_id: int | None, name: str | None,
                udid: str | None = None) -> dict:
    tool = active_ipatool()
    if not tool:
        return {"ok": False, "error": "ipatool не установлен"}

    known = load_known_apps()
    if not item_id:
        item_id = (known.get(bundle_id) or {}).get("item_id")
    if not item_id:
        found = catalogue_lookup(bundle_id)
        if found:
            item_id = found["item_id"]
            entry = known.get(bundle_id, {})
            entry.update(found)
            entry["source"] = "catalogue"
            known[bundle_id] = entry
            save_known_apps(known)
    if not item_id:
        return {
            "ok": False, "need_item_id": True,
            "error": (
                "Не удалось определить App Store ID: приложения нет ни в каталоге "
                "App Store, ни в памяти SideKit. Впиши ID вручную — его можно найти "
                "в интернете по названию приложения (в адресе страницы App Store "
                "число после «id»)."
            ),
        }

    # An id typed in by hand is worth remembering too - next time it just works.
    entry = known.get(bundle_id, {})
    entry["item_id"] = int(item_id)
    if name:
        entry.setdefault("name", name)
    entry.setdefault("source", "manual")
    known[bundle_id] = entry
    save_known_apps(known)

    with _restore_lock:
        if _restore_state["running"]:
            return {"ok": False, "error": "Уже идёт восстановление — дождись завершения."}
        _restore_state.update({
            "running": True, "bundle_id": bundle_id, "name": name or bundle_id,
            "stage": "starting", "percent": 0, "error": None,
        })
    threading.Thread(
        target=_run_restore_job,
        args=(tool, bundle_id, int(item_id), name or bundle_id, udid),
        daemon=True,
    ).start()
    return {"ok": True, "started": True, "item_id": int(item_id)}


# The running download, so it can be paused or called off. A download is a
# child process writing to a file: SIGSTOP/SIGCONT freeze and thaw it exactly
# where it stands, and killing it plus deleting the half-written file is a
# clean cancel.
_download_proc = None
_download_cancelled = False


def _freeze_process(proc, resume: bool) -> None:
    """Замораживает и размораживает скачивание. SIGSTOP/SIGCONT существуют
    только в Unix - на Windows обращение к ним просто падало, и кнопки паузы
    и отмены не делали ничего. Там то же самое умеет ntdll."""
    if IS_WINDOWS:
        PROCESS_ALL_ACCESS = 0x1F0FFF
        handle = ctypes.windll.kernel32.OpenProcess(PROCESS_ALL_ACCESS, False, proc.pid)
        if not handle:
            raise OSError("не получилось обратиться к процессу загрузки")
        try:
            call = (ctypes.windll.ntdll.NtResumeProcess if resume
                    else ctypes.windll.ntdll.NtSuspendProcess)
            status = call(handle)
            if status != 0:
                raise OSError("ntdll ответил " + hex(status & 0xFFFFFFFF))
        finally:
            ctypes.windll.kernel32.CloseHandle(handle)
        return
    proc.send_signal(signal.SIGCONT if resume else signal.SIGSTOP)


def _kill_process(proc) -> None:
    """Завершает скачивание вместе с тем, что оно успело породить."""
    if IS_WINDOWS:
        try:
            subprocess.run(["taskkill", "/PID", str(proc.pid), "/T", "/F"],
                           capture_output=True, timeout=15, **NO_CONSOLE)
            return
        except Exception:
            pass
    try:
        proc.terminate()
    except Exception:
        pass


def control_download(action: str) -> dict:
    global _download_cancelled
    proc = _download_proc
    if proc is None or proc.poll() is not None:
        return {"ok": False, "error": "Сейчас ничего не скачивается."}
    try:
        if action == "pause":
            _freeze_process(proc, resume=False)
            _set_download(paused=True)
        elif action == "resume":
            _freeze_process(proc, resume=True)
            _set_download(paused=False)
        elif action == "cancel":
            _download_cancelled = True
            # Замороженный процесс не отреагирует на просьбу завершиться,
            # пока его не разбудят.
            try:
                _freeze_process(proc, resume=True)
            except Exception:
                pass
            _kill_process(proc)
            _set_download(paused=False)
        else:
            return {"ok": False, "error": "Неизвестное действие"}
    except Exception as e:
        return {"ok": False, "error": str(e)}
    return {"ok": True}


def _set_download(**changes) -> None:
    with _download_lock:
        _download_state.update(changes)


def _stream_ipatool_download(cmd: list) -> tuple[int, str]:
    """Runs one ipatool download, feeding its progress bar into
    _download_state as it goes. Returns (exit code, full output)."""
    global _download_proc, _download_cancelled
    chunks: list = []
    _download_cancelled = False
    # stdin=DEVNULL: выгрузка ничего не должна спрашивать, но под pythonw на
    # Windows (окно без консоли) любой случайный запрос ipatool к вводу завис
    # бы навсегда на чтении stdin. Пустой ввод сразу отдаёт «конец файла», и
    # вместо вечного зависания получаем нормальное завершение.
    proc = subprocess.Popen(
        cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, bufsize=1, **NO_CONSOLE)
    _download_proc = proc
    # Сторож зависаний следит за РЕАЛЬНЫМ прогрессом закачки (процентом), а не за
    # выводом: ipatool постоянно перерисовывает строку «downloading 0%», это
    # байты в stdout — если мерить по ним, «висит на 0%» выглядело бы как живая
    # закачка и сторож не срабатывал бы никогда (так и было до .136). Два порога:
    #   FIRST_BYTE_LIMIT — закачка так и не началась (0%): Apple/сеть не отдаёт
    #     файл (вход и каталог при этом работают). Частый случай — сеть режет CDN.
    #   STALL_LIMIT — качал, но застрял на месте. Медленную-но-идущую («моросит»)
    #     не трогаем: порог сбрасывается на каждом росте процента.
    FIRST_BYTE_LIMIT = 90
    STALL_LIMIT = 180
    progress = [0]                       # максимальный виденный процент
    started = [False]                    # пошли ли реальные байты (percent > 0)
    last_advance = [time.monotonic()]
    stalled = [""]                       # "nostart" | "mid"
    stop_watch = threading.Event()

    def _watchdog():
        while not stop_watch.wait(5):
            if proc.poll() is not None:
                return
            idle = time.monotonic() - last_advance[0]
            limit = STALL_LIMIT if started[0] else FIRST_BYTE_LIMIT
            if idle > limit:
                stalled[0] = "mid" if started[0] else "nostart"
                try:
                    proc.kill()
                except Exception:
                    pass
                return

    watcher = threading.Thread(target=_watchdog, daemon=True)
    watcher.start()
    try:
        buf = ""
        while True:
            piece = proc.stdout.read(256)
            if not piece:
                break
            chunks.append(piece)
            buf += piece
            parts = re.split(r"[\r\n]", buf)
            buf = parts[-1]
            for part in parts[:-1]:
                _apply_progress_line(part)
            _apply_progress_line(buf)
            # Прогресс вырос — значит байты реально идут, сбрасываем таймер.
            with _download_lock:
                pct = _download_state.get("percent") or 0
            if pct > progress[0]:
                progress[0] = pct
                started[0] = True
                last_advance[0] = time.monotonic()
        rc = proc.wait(timeout=30)
        if stalled[0] == "nostart":
            chunks.append(
                f"\nСкачивание не началось за {FIRST_BYTE_LIMIT} сек: вход в Apple ID и "
                "каталог работают, но сам файл приложения не идёт — обычно это сеть "
                "(Wi-Fi/провайдер) режет загрузку с серверов Apple. Попробуй другую "
                "сеть — раздай интернет с телефона (4G/5G) — или повтори позже."
            )
        elif stalled[0] == "mid":
            chunks.append(
                f"\nСкачивание застряло на {progress[0]}%: Apple перестала отдавать файл. "
                "Попробуй ещё раз или смени сеть (раздай интернет с телефона)."
            )
        return rc, "".join(chunks)
    finally:
        stop_watch.set()
        _download_proc = None


def _download_succeeded(rc: int, raw: str, out_path: Path) -> bool:
    # ipatool's own JSON "success" field is more trustworthy than the exit
    # code; fall back to the exit code when there's no JSON to read.
    for line in reversed(raw.strip().splitlines()):
        line = line.strip()
        if line.startswith("{"):
            try:
                success = json.loads(line).get("success")
                if success is not None:
                    return bool(success) and out_path.exists()
            except Exception:
                pass
            break
    return rc == 0 and out_path.exists()


def _run_download_job(tool: str, bundle_id: str, purchase: bool, out_path: Path,
                      to_desktop: bool = False, udid: str | None = None) -> None:
    # Deliberately NOT passing --non-interactive: that flag is what makes
    # ipatool skip creating its own progress bar. Download doesn't need a
    # terminal for anything else (no password/2FA prompt happens here,
    # that's only in `auth login`), so this is the only way to get a real
    # 0-100% number straight from ipatool's own byte counter instead of
    # faking a progress bar client-side.
    common = ["-o", str(out_path), "--format", "json"] + ipatool_keychain_args()
    if purchase:
        common += ["--purchase"]

    try:
        rc, raw = _stream_ipatool_download([tool, "download", "-b", bundle_id] + common)
    except Exception as e:
        remember_error("выгрузка .ipa", str(e))
        with _download_lock:
            _download_state.update({"running": False, "status": "error", "error": str(e)})
        return

    # A cancelled download exits non-zero with a half-written file - that is
    # the user's own doing, not a failure to report as one.
    if _download_cancelled:
        out_path.unlink(missing_ok=True)
        with _download_lock:
            _download_state.update({
                "running": False, "status": "cancelled", "paused": False,
                "error": None, "path": None,
            })
        return

    ok = _download_succeeded(rc, raw, out_path)
    item_id = None

    # "app not found" means the App Store catalogue has no entry for this
    # bundle id - which is what happens to apps that were pulled from the
    # store (Avito, Tinkoff and friends). Looking the app up BY BUNDLE ID is
    # what fails; downloading by numeric id still works if the account has a
    # license, and the connected iPhone can tell us that id.
    if not ok and "app not found" in raw.lower():
        # Числовой ID ищем по цепочке: подключённый телефон → память SideKit
        # (её пополняет и телефон, и восстановление) → каталог (вдруг вернулось
        # в продажу / другой регион). Память — чтобы выгрузка работала и без
        # подключённого телефона: раньше без него тут был тупик.
        item_id = device_app_item_id(bundle_id, udid) or _known_item_id(bundle_id)
        if not item_id:
            found = catalogue_lookup(bundle_id)
            if found:
                item_id = found["item_id"]
                _remember_item_id(bundle_id, item_id, found.get("name"))
        if item_id:
            with _download_lock:
                _download_state.update({"percent": 0, "downloaded": None, "total": None})
            try:
                rc, retry_raw = _stream_ipatool_download(
                    [tool, "download", "-i", str(item_id)] + common
                )
                raw = raw + "\n" + retry_raw
                ok = _download_succeeded(rc, retry_raw, out_path)
                if ok:
                    _remember_item_id(bundle_id, item_id)
            except Exception as e:
                raw = raw + f"\nповтор по App Store ID {item_id} не удался: {e}"
        else:
            raw += (
                "\nЭтого приложения нет в каталоге App Store, его App Store ID "
                "не нашёлся ни на подключённом iPhone, ни в памяти SideKit."
            )

    # Покупка не прошла («временно недоступно» / «failed to purchase»): часто
    # это приложение, которое аккаунт УЖЕ получил, но Apple не даёт «купить» его
    # заново (убрали из магазина в регионе). Для таких скачивание БЕЗ --purchase
    # (просто отдать уже купленное) нередко проходит. Пробуем, если покупали.
    if (not ok and purchase
            and re.search(r"temporarily unavailable|failed to purchase", raw, re.I)):
        nopurch = [c for c in common if c != "--purchase"]
        retry_cmd = ([tool, "download", "-i", str(item_id)] if item_id
                     else [tool, "download", "-b", bundle_id]) + nopurch
        with _download_lock:
            _download_state.update({"percent": 0, "downloaded": None, "total": None})
        try:
            rc, np_raw = _stream_ipatool_download(retry_cmd)
            raw = raw + "\n[без покупки]\n" + np_raw
            ok = _download_succeeded(rc, np_raw, out_path)
            if ok and item_id:
                _remember_item_id(bundle_id, item_id)
        except Exception as e:
            raw = raw + f"\nповтор без покупки не удался: {e}"

    error_text = None
    if not ok:
        error_text = humanize_apple_error(raw) or _extract_error_text(raw)
        low = error_text.lower()
        if _looks_like_lost_session(error_text):
            # ipatool can no longer read its saved Apple ID session. SideKit
            # tracks login separately (a local file, so that checking it
            # doesn't trigger a Keychain prompt), and that record is now
            # lying - clear it so the app asks for a login instead of
            # failing every download at 0% while claiming to be signed in.
            _clear_login_state()
            _invalidate_auth_status()
            error_text = (
                "Сессия Apple ID потеряна — ipatool больше не видит сохранённый вход.\n"
                "Войди в Apple ID заново, после этого выгрузка заработает."
            )
        elif "app not found" in low:
            error_text = (
                "Этого приложения больше нет в каталоге App Store — его оттуда удалили.\n"
                "SideKit попробовал обойти это, взяв App Store ID прямо с подключённого "
                "iPhone, но не получилось: либо приложение на телефоне не установлено, "
                "либо оно попало туда не из App Store."
            )
        elif "license" in low:
            error_text += (
                "\n\nУ этого Apple ID нет лицензии на приложение — оно ни разу не "
                "скачивалось под этим аккаунтом, а раз его убрали из App Store, "
                "получить лицензию заново уже нельзя."
            )
        elif "not available" in low or "unavailable" in low or "region" in low:
            error_text += (
                "\n\nПохоже, это приложение недоступно в App Store для аккаунта "
                "или региона, с которого выполнен вход."
            )

    # Пишем провал выгрузки в отчёт: раньше ошибку видело только окно (баннер),
    # а в «ПОСЛЕДНИЕ НЕУДАЧИ» ничего не попадало — и отчёты приходили пустыми,
    # ошибку выгрузки по ним было не разобрать.
    if not ok:
        remember_error("выгрузка .ipa", error_text or raw)

    final_path = str(out_path)
    # Выгрузка «на Рабочий стол»: файл скачан в доступную папку, теперь кладём
    # его на стол через Finder (у него доступ есть даже без FDA у движка).
    if ok and to_desktop:
        moved = move_to_desktop(str(out_path))
        if moved:
            final_path = moved
    with _download_lock:
        _download_state.update({
            "running": False,
            "status": "done" if ok else "error",
            "percent": 100 if ok else _download_state.get("percent", 0),
            "path": final_path if ok else None,
            "error": error_text,
            "raw": raw,
        })
    # Показать выгруженный .ipa в Finder — и на столе, и в запасной папке.
    if ok:
        try:
            reveal_in_finder(final_path)
        except Exception:
            pass


def ipatool_download(bundle_id: str, purchase: bool, dest_path: str | None,
                     to_desktop: bool = False) -> dict:
    """Starts the download as a background job instead of blocking, so the
    frontend can poll /api/download-progress for a real percentage instead
    of staring at an indeterminate spinner."""
    tool = active_ipatool()
    if not tool:
        return {"ok": False, "error": "ipatool не установлен"}
    with _download_lock:
        if _download_state["running"]:
            return {"ok": False, "error": "Уже что-то выгружается — дождись завершения."}
        out_path = Path(dest_path) if dest_path else (DOWNLOADS_DIR / f"{bundle_id}.ipa")
        problem = check_writable_dir(out_path.parent)
        if problem:
            return {"ok": False, "error": problem}
        _download_state.update({
            "running": True, "bundle_id": bundle_id, "percent": 0,
            "downloaded": None, "total": None, "status": "running",
            "path": str(out_path), "error": None, "raw": "", "to_desktop": bool(to_desktop),
        })
    threading.Thread(target=_run_download_job,
                     args=(tool, bundle_id, purchase, out_path, to_desktop), daemon=True).start()
    return {"ok": True, "started": True}


def get_download_progress() -> dict:
    with _download_lock:
        return dict(_download_state)


def list_downloaded_ipas() -> list:
    if not DOWNLOADS_DIR.exists():
        return []
    return sorted(str(p) for p in DOWNLOADS_DIR.glob("*.ipa"))


# ---------------------------------------------------------------------------
# pymobiledevice3-backed actions
# ---------------------------------------------------------------------------

_dev_detail_cache: dict = {"sig": None, "devices": None}


def list_devices() -> dict:
    # --usb restricts this to devices physically plugged in right now.
    # Without it, usbmuxd also reports devices it remembers over Wi-Fi
    # sync (even ones that used to be connected and are just on the same
    # network now), which is not what "what's plugged in" should mean here.
    rc_simple, out_simple, err_simple = pmd3("usbmux", "list", "--simple", "--usb", timeout=15)
    cable: list[str] = []
    try:
        cable = json.loads(out_simple)
    except Exception:
        pass
    cable = list(dict.fromkeys(cable))

    # А теперь без --usb: сюда попадают и телефоны, доступные по Wi-Fi. Такое
    # возможно, если телефон хоть раз подключали кабелем и включена
    # синхронизация по сети - тогда он отвечает и без провода.
    rc_all, out_all, err_all = pmd3("usbmux", "list", "--simple", timeout=15)
    everything: list[str] = []
    try:
        everything = json.loads(out_all)
    except Exception:
        everything = list(cable)
    everything = list(dict.fromkeys(everything))
    over_wifi = [u for u in everything if u not in cable]
    udids = cable + over_wifi

    if not udids:
        # Nothing physically detected at the USB level - a real "not
        # connected / bad cable" situation, not a trust problem.
        return {"ok": rc_simple == 0, "devices": [], "raw": out_simple + err_simple}

    # Экономия батареи: детальное чтение (usbmux list) — самый тяжёлый вызов
    # (запуск ещё одного Python-процесса). Пока набор подключённых устройств не
    # изменился и доверие у всех уже подтверждено, повторно его не делаем —
    # отдаём прошлый результат. Как только состав меняется или где-то ждёт
    # «Доверять» — читаем заново, чтобы поймать смену.
    sig = (tuple(cable), tuple(over_wifi))
    c = _dev_detail_cache
    if (c.get("sig") == sig and c.get("devices") is not None
            and not any(d.get("needs_trust") for d in c["devices"])):
        return {"ok": True, "devices": [dict(d) for d in c["devices"]], "raw": "cache"}

    # Step 2: try to get friendly details (name/model/iOS version), which
    # DOES require the pairing/trust dialog to have been accepted. If this
    # fails, we still know from step 1 that something is plugged in, so we
    # show it with a "needs trust" flag instead of hiding it entirely.
    rc_full, out_full, err_full = pmd3("usbmux", "list", timeout=30)
    devices = []
    seen_udids = set()
    try:
        raw = json.loads(out_full)
        for d in raw:
            udid = d.get("UniqueDeviceID") or d.get("SerialNumber") or ""
            if udid in seen_udids:
                continue  # same device reported more than once - skip
            seen_udids.add(udid)
            devices.append({
                "udid": udid,
                "name": d.get("DeviceName", "?"),
                "product": d.get("ProductType", "?"),
                "ios": d.get("ProductVersion", "?"),
                "needs_trust": False,
                "over_wifi": udid in over_wifi,
            })
        for udid in udids:
            if udid not in seen_udids:
                devices.append({
                    "udid": udid, "name": "iPhone/iPad (не подтверждено доверие)",
                    "product": "?", "ios": "?", "needs_trust": True,
                    "over_wifi": udid in over_wifi,
                })
    except Exception:
        # Full lookup failed entirely (typically: trust not yet accepted on
        # ANY of the connected devices) - fall back to showing bare UDIDs
        # so the user at least sees "something is connected".
        for udid in udids:
            devices.append({
                "udid": udid, "name": "iPhone/iPad (не подтверждено доверие)",
                "product": "?", "ios": "?", "needs_trust": True,
                "over_wifi": udid in over_wifi,
            })

    _dev_detail_cache["sig"] = sig
    _dev_detail_cache["devices"] = [dict(d) for d in devices]
    return {"ok": True, "devices": devices, "raw": out_full + err_full}


_install_lock = threading.Lock()
_install_state = {"running": False, "percent": 0, "status": "idle", "error": None, "raw": ""}


def _apply_install_progress_line(line: str) -> None:
    # pymobiledevice3 logs lines like "42% Complete" while installing
    # (from installation_proxy's own completion watcher) - same idea as
    # ipatool's download progress bar, just a different tool/format.
    m = re.search(r"(\d{1,3})\s*%", line)
    if not m:
        return
    percent = min(100, max(0, int(m.group(1))))
    with _install_lock:
        if not _install_state["running"]:
            return
        _install_state["percent"] = max(_install_state["percent"], percent)


# How long an install may sit at the same percentage before it is declared
# stuck. A real install streams the whole .ipa across USB and then reports
# steady progress; several minutes of complete silence means it is waiting on
# something that will never arrive (a locked phone, a device that went away),
# and hanging there forever is worse than saying so.
INSTALL_STALL_SECONDS = 240

_install_proc = None
_install_cancelled = False


def cancel_install() -> dict:
    global _install_cancelled
    proc = _install_proc
    if proc is None or proc.poll() is not None:
        return {"ok": False, "error": "Сейчас ничего не устанавливается."}
    _install_cancelled = True
    try:
        proc.terminate()
    except Exception as e:
        return {"ok": False, "error": str(e)}
    return {"ok": True}


_VERIFY_INSTALL_SCRIPT = r'''
import asyncio, inspect, json, sys
from pymobiledevice3.lockdown import create_using_usbmux
from pymobiledevice3.services.installation_proxy import InstallationProxyService

async def main():
    udid = sys.argv[1] or None
    bundle_id = sys.argv[2]
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown
    proxy = InstallationProxyService(lockdown)
    # Спрашиваем ровно про одно приложение и только нужные поля.
    found = proxy.lookup(options={
        "BundleIDs": [bundle_id],
        "ReturnAttributes": ["CFBundleIdentifier", "CFBundleShortVersionString", "CFBundleVersion"],
    })
    if inspect.iscoroutine(found):
        found = await found
    info = (found or {}).get(bundle_id)
    print(json.dumps({"installed": bool(info), "info": info or {}}, ensure_ascii=False))

asyncio.run(main())
'''


def bundle_id_of_ipa(ipa_path: str) -> str | None:
    """Достаёт идентификатор приложения прямо из файла .ipa."""
    try:
        import plistlib, zipfile
        with zipfile.ZipFile(ipa_path) as archive:
            name = next((n for n in archive.namelist()
                         if n.count("/") == 3 and n.endswith(".app/Info.plist")
                         and n.startswith("Payload/")), None)
            if not name:
                name = next((n for n in archive.namelist()
                             if n.startswith("Payload/") and n.endswith(".app/Info.plist")), None)
            if not name:
                return None
            return plistlib.loads(archive.read(name)).get("CFBundleIdentifier")
    except Exception:
        return None


def confirm_installed_on_phone(ipa_path: str, udid: str | None) -> tuple:
    """Спрашивает у самого телефона, появилось ли приложение. Пока телефон не
    подтвердил, писать «установлено» нельзя: команда может завершиться без
    ошибки, а приложение так и не появиться."""
    bundle_id = bundle_id_of_ipa(ipa_path)
    if not bundle_id:
        # Такое бывает, если к файлу нет доступа (например, macOS не пустила к
        # папке). Молчать нельзя: иначе «установлено» написано без проверки.
        remember_error("подтверждение установки",
                       "не удалось прочитать идентификатор из " + str(ipa_path)
                       + " — сверка с телефоном пропущена")
        return True, "идентификатор из файла не прочитался — сверка пропущена"
    for attempt in range(6):                 # телефону нужно немного времени
        answer = _run_device_script(_VERIFY_INSTALL_SCRIPT, udid, timeout=90,
                                    extra_args=[bundle_id])
        if answer and answer.get("installed"):
            version = (answer.get("info") or {}).get("CFBundleShortVersionString", "")
            return True, bundle_id + (" " + str(version) if version else "")
        time.sleep(2)
    return False, bundle_id


def _run_install_job(ipa_path: str, udid: str | None) -> None:
    global _install_proc, _install_cancelled
    args = [PYTHON_EXE, "-W", "ignore", "-m", "pymobiledevice3", "apps", "install", ipa_path]
    if udid:
        args += ["--udid", udid]
    chunks = []
    _install_cancelled = False
    stalled = {"flag": False}
    try:
        proc = subprocess.Popen(
            args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1, **NO_CONSOLE)
        _install_proc = proc

        def watchdog():
            last_seen = (-1, time.time())
            while proc.poll() is None:
                time.sleep(5)
                with _install_lock:
                    percent = _install_state.get("percent", 0)
                if percent != last_seen[0]:
                    last_seen = (percent, time.time())
                elif time.time() - last_seen[1] > INSTALL_STALL_SECONDS:
                    stalled["flag"] = True
                    try:
                        proc.terminate()
                    except Exception:
                        pass
                    return

        threading.Thread(target=watchdog, daemon=True).start()

        buf = ""
        while True:
            piece = proc.stdout.read(256)
            if not piece:
                break
            chunks.append(piece)
            buf += piece
            parts = re.split(r"[\r\n]", buf)
            buf = parts[-1]
            for part in parts[:-1]:
                _apply_install_progress_line(part)
            _apply_install_progress_line(buf)
        rc = proc.wait(timeout=30)
    except Exception as e:
        with _install_lock:
            _install_state.update({"running": False, "status": "error", "error": str(e)})
        return
    finally:
        _install_proc = None

    raw = "".join(chunks)
    ok = rc == 0 and not stalled["flag"] and not _install_cancelled

    if _install_cancelled:
        error = None
        status = "cancelled"
    elif stalled["flag"]:
        status = "error"
        error = (
            "Установка встала и не двигалась несколько минут.\n\n"
            "Обычно это значит, что iPhone заблокирован или отключился. "
            "Разблокируй телефон, держи его подключённым и попробуй ещё раз."
        )
    else:
        status = "done" if ok else "error"
        error = None if ok else (humanize_apple_error(raw)
                                 or _clean_python_traceback(raw) or _extract_error_text(raw))
        if ok:
            confirmed, detail = confirm_installed_on_phone(ipa_path, udid)
            if not confirmed:
                status = "error"
                error = ("Команда установки завершилась, но телефон не подтвердил, "
                         "что приложение появилось (" + detail + ").\n\n"
                         "Проверь на телефоне: если значка нет, разблокируй его "
                         "и попробуй ещё раз.")
                remember_error("установка на iPhone", "нет подтверждения от телефона: " + detail)

    with _install_lock:
        _install_state.update({
            "running": False,
            "status": status,
            "percent": 100 if ok else _install_state.get("percent", 0),
            "error": error,
            "raw": raw,
        })


def install_ipa(ipa_path: str, udid: str | None) -> dict:
    """Starts install as a background job (same pattern as the export
    download) so the frontend can show a real progress bar instead of an
    indeterminate spinner."""
    problem = (check_readable(ipa_path)
               or check_ios_compatibility(Path(ipa_path), udid)
               or check_free_space(Path(ipa_path), udid))
    if problem:
        return {"ok": False, "error": problem}
    with _install_lock:
        if _install_state["running"]:
            return {"ok": False, "error": "Уже что-то устанавливается — дождись завершения."}
        _install_state.update({"running": True, "percent": 0, "status": "running", "error": None, "raw": ""})
    threading.Thread(target=_run_install_job, args=(ipa_path, udid), daemon=True).start()
    return {"ok": True, "started": True}


def get_install_progress() -> dict:
    with _install_lock:
        return dict(_install_state)


def uninstall_app(bundle_id: str, udid: str | None) -> dict:
    args = ["apps", "uninstall", bundle_id]
    if udid:
        args += ["--udid", udid]
    rc, out, err = pmd3(*args, timeout=60)
    return {"ok": rc == 0, "raw": out + err}


def list_apps(udid: str | None, include_system: bool) -> dict:
    args = ["apps", "list", "--type", "Any" if include_system else "User"]
    if udid:
        args += ["--udid", udid]
    rc, out, err = pmd3(*args, timeout=60)
    apps = []
    try:
        raw = json.loads(out)
        for bundle_id, info in raw.items():
            apps.append({
                "bundle_id": bundle_id,
                "name": info.get("CFBundleDisplayName") or info.get("CFBundleName") or bundle_id,
                "version": info.get("CFBundleShortVersionString", ""),
                "system": info.get("ApplicationType") != "User",
            })
        apps.sort(key=lambda a: a["name"].lower())
    except Exception:
        pass
    return {"ok": rc == 0, "apps": apps, "raw": out + err}


# ---------------------------------------------------------------------------
# app icons
#
# The device itself is the only place these can come from: apps pulled from
# the App Store (and anything sideloaded) have no catalogue artwork left to
# fetch, but SpringBoard still hands over exactly the icon shown on the home
# screen. Fetching happens once per app and is cached on disk, because each
# icon is a separate round trip over USB - fine as a one-off, far too slow to
# repeat every time the list is drawn.
# ---------------------------------------------------------------------------

ICONS_DIR = LOCK_DIR / "icons"
SAFE_BUNDLE_ID = re.compile(r"[A-Za-z0-9._-]{1,200}")

_ICONS_SCRIPT = r'''
import asyncio, inspect, json, pathlib, sys
from pymobiledevice3.lockdown import create_using_usbmux
from pymobiledevice3.services.springboard import SpringBoardServicesService

async def main():
    out_dir = pathlib.Path(sys.argv[1])
    udid = sys.argv[2] or None
    bundle_ids = json.loads(sys.stdin.read())
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown
    springboard = SpringBoardServicesService(lockdown)
    connect = getattr(springboard, "connect", None)
    if connect:
        opened = connect()
        if inspect.iscoroutine(opened):
            await opened
    for bundle_id in bundle_ids:
        try:
            data = springboard.get_icon_pngdata(bundle_id)
            if inspect.iscoroutine(data):
                data = await data
            data = bytes(data)
            # Only keep real PNGs - a failed lookup can come back as an
            # empty or truncated blob, and a broken file in the cache would
            # never be retried.
            if data.startswith(b"\x89PNG\r\n\x1a\n"):
                (out_dir / (bundle_id + ".png")).write_bytes(data)
        except Exception:
            pass

asyncio.run(main())
'''

_icons_lock = threading.Lock()
_icons_fetching = False


def icon_path(bundle_id: str) -> Path:
    return ICONS_DIR / f"{bundle_id}.png"


# While an app is still installing, iOS hands out a placeholder instead of its
# icon - the grey wireframe grid. Cached forever, that placeholder becomes the
# app's face in SideKit even years later. The giveaway is weight: the
# placeholder is ~11 KB where real icons run 30-70 KB.
PLACEHOLDER_ICON_LIMIT = 20 * 1024
ICON_RECHECK_SECONDS = 0


def icon_needs_refresh(bundle_id: str) -> bool:
    path = icon_path(bundle_id)
    if bundle_id in _store_icon_marks():
        # Значок взят из App Store. Он бывает меньше телефонного, и раньше
        # его принимали за заглушку и затирали обратно серым квадратом.
        return False
    try:
        stats = path.stat()
    except OSError:
        return True   # нет файла
    if stats.st_size >= PLACEHOLDER_ICON_LIMIT:
        return False
    return time.time() - stats.st_mtime > ICON_RECHECK_SECONDS


def prefetch_icons(bundle_ids: list, udid: str | None) -> None:
    """Kick off a background fetch for every icon not already cached. One
    subprocess handles the whole batch over a single device connection."""
    global _icons_fetching
    with _icons_lock:
        if _icons_fetching:
            return
        missing = [
            b for b in bundle_ids
            if SAFE_BUNDLE_ID.fullmatch(b or "") and icon_needs_refresh(b)
        ]
        if not missing:
            return
        # Claimed before the thread starts, so an icon request arriving
        # immediately after knows to wait rather than give up.
        _icons_fetching = True

    def job():
        global _icons_fetching
        try:
            ICONS_DIR.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                [PYTHON_EXE, "-W", "ignore", "-c", _ICONS_SCRIPT, str(ICONS_DIR), udid or ""],
                input=json.dumps(missing), text=True, capture_output=True, timeout=600, **NO_CONSOLE)
        except Exception:
            pass
        finally:
            with _icons_lock:
                _icons_fetching = False

    threading.Thread(target=job, daemon=True).start()


_store_icon_lock = threading.Lock()
# Значки из App Store тянет один фоновый работник. Раньше их тянул сам запрос
# окна под общим замком: до 4 стран по 20 с + картинка 40 с на значок, и
# запросы значков занимали все соединения окна — «Установленные» и статус
# раздачи висели на «загружаю» до перезапуска.
_icon_wanted: set = set()
_icon_wanted_lock = threading.Lock()
_icon_worker_on = False
_icon_failed: dict = {}


def _queue_store_icon(bundle_id: str) -> None:
    global _icon_worker_on
    if time.time() - _icon_failed.get(bundle_id, 0) < 600:
        return                              # недавно не нашли — не долбим Apple
    with _icon_wanted_lock:
        _icon_wanted.add(bundle_id)
        if _icon_worker_on:
            return
        _icon_worker_on = True
    threading.Thread(target=_icon_worker, daemon=True).start()


def _icon_worker() -> None:
    global _icon_worker_on
    while True:
        with _icon_wanted_lock:
            batch = sorted(_icon_wanted)[:100]
            _icon_wanted.difference_update(batch)
            if not batch:
                _icon_worker_on = False
                return
        try:
            with _store_icon_lock:
                fetch_store_icons(batch)
        except Exception as e:
            remember_error("значки App Store", str(e))
        marks = _store_icon_marks()
        for bundle_id in batch:
            if bundle_id not in marks:
                _icon_failed[bundle_id] = time.time()
STORE_ICON_MARKS = ICONS_DIR / "from_store.json"


def _store_icon_marks() -> set:
    """Какие значки уже взяты из App Store. Без этой пометки маленький, но
    настоящий значок магазина каждый раз считался бы заглушкой."""
    try:
        return set(json.loads(STORE_ICON_MARKS.read_text(encoding="utf-8")))
    except Exception:
        return set()


def _save_store_icon_marks(marks: set) -> None:
    try:
        ICONS_DIR.mkdir(parents=True, exist_ok=True)
        STORE_ICON_MARKS.write_text(json.dumps(sorted(marks)), encoding="utf-8")
    except Exception:
        pass


def icon_content_type(data: bytes) -> str:
    """Значки с телефона приходят в PNG, из App Store - обычно в JPEG."""
    if data[:8].startswith(b"\x89PNG"):
        return "image/png"
    if data[:3] == b"\xff\xd8\xff":
        return "image/jpeg"
    return "application/octet-stream"


def resolve_missing_store_ids(bundle_ids: list) -> int:
    """Достаёт App Store ID по внутреннему имени приложения. Телефон знает ID
    только у того, что ставилось из App Store; у перенесённого или
    поставленного из файла отметки нет. Зато магазин умеет искать по имени -
    если приложение из каталога не убрали."""
    if _download_state.get("running") or _install_state.get("running") or _login_running:
        return 0
    known = load_known_apps() or {}
    found_now = 0
    for bundle_id in bundle_ids:
        entry = known.get(bundle_id)
        if not isinstance(entry, dict) or entry.get("item_id") or entry.get("no_store_id"):
            continue
        got = None
        for country in ("ru", "us", "kz", "by"):
            try:
                raw = _fetch("https://itunes.apple.com/lookup?country=" + country
                             + "&bundleId=" + bundle_id, timeout=25)
                answer = json.loads(raw.decode("utf-8", "replace"))
            except Exception:
                continue
            if answer.get("resultCount"):
                item = answer["results"][0]
                got = {"item_id": item.get("trackId"), "name": item.get("trackName")}
                break
            time.sleep(0.1)
        if got and got.get("item_id"):
            entry["item_id"] = got["item_id"]
            if not entry.get("name") or entry.get("name") == bundle_id:
                entry["name"] = got["name"]
            found_now += 1
        else:
            # Помечаем, чтобы не спрашивать магазин об этом же каждый раз.
            entry["no_store_id"] = True
    if found_now or bundle_ids:
        save_known_apps(known)
    return found_now


def fetch_store_icons(bundle_ids: list) -> int:
    """Достаёт настоящие значки из App Store для приложений, которых на этом
    телефоне нет - у них неоткуда взяться значку с устройства, и раньше вместо
    них стояли серые заглушки. Идентификаторы у нас уже записаны в базе."""
    known = load_known_apps() or {}
    marks = _store_icon_marks()
    wanted = {}
    for bundle_id in bundle_ids:
        if not SAFE_BUNDLE_ID.fullmatch(bundle_id or ""):
            continue
        if bundle_id in marks:
            continue                       # уже брали из App Store
        existing = icon_path(bundle_id)
        if existing.exists():
            try:
                # Телефон отдаёт серую заглушку для приложений, которых на нём
                # нет. Файл вроде есть - а смотреть не на что, поэтому такие
                # заменяем настоящим значком из App Store.
                if existing.stat().st_size >= PLACEHOLDER_ICON_LIMIT:
                    continue
            except OSError:
                pass
        entry = known.get(bundle_id) or {}
        item_id = entry.get("item_id")
        if item_id:
            wanted[str(item_id)] = bundle_id
    if not wanted:
        return 0

    if _download_state.get("running") or _install_state.get("running") or _login_running:
        # Скачивание, установка и вход идут к тем же серверам Apple. Тянуть
        # в это время сотни значков - мешать человеку в самый неподходящий
        # момент: вход и так отвечает не с первого раза.
        return 0
    saved = 0
    ids = list(wanted)
    # Магазин у Apple разный по странам: российское приложение в американском
    # каталоге просто не найдётся. Поэтому спрашиваем по очереди.
    for country in ("ru", "us", "kz", "by"):
        ids = [i for i in ids if wanted[i] not in marks]
        if not ids:
            break
        for start in range(0, len(ids), 100):      # Apple принимает пачками
            batch = ids[start:start + 100]
            try:
                raw = _fetch("https://itunes.apple.com/lookup?country=" + country
                             + "&id=" + ",".join(batch), timeout=40)
                answer = json.loads(raw.decode("utf-8", "replace"))
            except Exception as e:
                remember_error("значки из App Store", str(e)[:200])
                continue
            saved += _save_icons_from_lookup(answer, wanted, marks)
    _save_store_icon_marks(marks)
    return saved


def _save_icons_from_lookup(answer: dict, wanted: dict, marks: set) -> int:
    saved = 0
    if True:
        for item in answer.get("results", []):
            bundle_id = wanted.get(str(item.get("trackId")))
            url = item.get("artworkUrl100") or item.get("artworkUrl60")
            if not bundle_id or not url:
                continue
            # Значок покрупнее: у Apple размер зашит прямо в адрес.
            url = url.replace("/100x100bb", "/256x256bb").replace("/60x60bb", "/256x256bb")
            try:
                data = _fetch(url, timeout=40)
                time.sleep(0.15)       # небольшая пауза, чтобы не долбить Apple
                if len(data) > 500:
                    ICONS_DIR.mkdir(parents=True, exist_ok=True)
                    icon_path(bundle_id).write_bytes(data)
                    marks.add(bundle_id)
                    saved += 1
            except Exception:
                continue
    return saved


def repair_store_icons() -> int:
    """Возвращает настоящие значки тем приложениям, которым телефон успел
    подсунуть свою серую заглушку. Заглушка у всех одна и та же, поэтому
    находим её по самому частому содержимому."""
    try:
        from collections import Counter
        digests = {}
        for file in ICONS_DIR.glob("*.png"):
            try:
                if file.stat().st_size < PLACEHOLDER_ICON_LIMIT:
                    digests[file.stem] = hashlib.sha256(file.read_bytes()).hexdigest()
            except OSError:
                continue
        if not digests:
            return 0
        common, count = Counter(digests.values()).most_common(1)[0]
        if count < 5:
            return 0                      # одинаковых мало - это не заглушка
        broken = [name for name, digest in digests.items() if digest == common]
        marks = _store_icon_marks()
        marks.difference_update(broken)
        _save_store_icon_marks(marks)
        for name in broken:
            try:
                icon_path(name).unlink()
            except OSError:
                pass
        return fetch_store_icons(broken)
    except Exception as e:
        remember_error("починка значков", str(e)[:200])
        return 0


def read_cached_icon(bundle_id: str, wait_seconds: float = 45.0) -> bytes | None:
    """The cached icon, waiting for the batch fetch to reach this app if one
    is still running."""
    if not SAFE_BUNDLE_ID.fullmatch(bundle_id or ""):
        return None
    path = icon_path(bundle_id)
    deadline = time.time() + wait_seconds
    while True:
        if path.exists():
            try:
                return path.read_bytes()
            except Exception:
                return None
        with _icons_lock:
            still_fetching = _icons_fetching
        if not still_fetching or time.time() > deadline:
            return None
        time.sleep(0.25)


def _tk_dialog(kind: str, title: str, default_name: str = "") -> dict:
    """File dialogs on Windows, drawn by the Tk toolkit that ships with
    Python. Runs in a separate process because Tk insists on owning the main
    thread, which this server's is not."""
    script = (
        "import sys, tkinter as tk\n"
        "from tkinter import filedialog\n"
        "root = tk.Tk(); root.withdraw(); root.attributes('-topmost', True)\n"
        "kind, title, name = sys.argv[1], sys.argv[2], sys.argv[3]\n"
        "if kind == 'open':\n"
        "    path = filedialog.askopenfilename(title=title,\n"
        "        filetypes=[('Приложения iOS', '*.ipa'), ('Все файлы', '*.*')])\n"
        "else:\n"
        "    path = filedialog.asksaveasfilename(title=title, initialfile=name,\n"
        "        defaultextension='.ipa', filetypes=[('Приложения iOS', '*.ipa')])\n"
        "print(path or '')\n"
    )
    try:
        result = subprocess.run(
            [PYTHON_EXE, "-c", script, kind, title, default_name],
            capture_output=True, text=True, timeout=600, **NO_CONSOLE)
    except Exception as e:
        return {"ok": False, "error": str(e)}
    path = (result.stdout or "").strip()
    if not path:
        return {"ok": False, "cancelled": True}
    return {"ok": True, "path": path}


def desktop_dir() -> Path:
    """Рабочий стол - место, куда выгруженный .ipa попадает без вопросов."""
    candidate = Path(os.environ.get("USERPROFILE", Path.home())) / "Desktop" if IS_WINDOWS \
        else Path.home() / "Desktop"
    return candidate if candidate.is_dir() else Path.home()


def auto_ipa_path(name: str, bundle_id: str) -> Path:
    """Имя файла по названию приложения. Если такой уже лежит - добавляется
    номер, чтобы прошлая выгрузка не затиралась молча."""
    base = (name or bundle_id or "app").strip()
    for bad in '/\\:*?"<>|':
        base = base.replace(bad, "-")
    base = base.strip(". ") or "app"
    folder = desktop_dir()
    target = folder / (base + ".ipa")
    n = 2
    while target.exists():
        target = folder / f"{base} ({n}).ipa"
        n += 1
    return target


def pick_ipa_files() -> dict:
    """Выбор сразу нескольких .ipa: один раз показал файлы - и все они уходят
    в очередь на установку, без возвращения к диалогу за каждым."""
    if IS_WINDOWS:
        script = (
            "import tkinter as tk\n"
            "from tkinter import filedialog\n"
            "root = tk.Tk(); root.withdraw(); root.attributes('-topmost', True)\n"
            "paths = filedialog.askopenfilenames(title='Выбери .ipa файлы',\n"
            "    filetypes=[('Приложения iOS', '*.ipa'), ('Все файлы', '*.*')])\n"
            "print('\\n'.join(paths))\n"
        )
        try:
            result = subprocess.run([PYTHON_EXE, "-c", script],
                                    capture_output=True, text=True, timeout=600, **NO_CONSOLE)
        except Exception as e:
            return {"ok": False, "error": str(e)}
        out = result.stdout or ""
    else:
        script = (
            "activate\n"
            'set chosen to choose file with prompt "Выбери .ipa файлы" '
            "with multiple selections allowed\n"
            'set out to ""\n'
            "repeat with f in chosen\n"
            "    set out to out & POSIX path of f & linefeed\n"
            "end repeat\n"
            "return out"
        )
        try:
            result = subprocess.run(["osascript", "-e", script],
                                    capture_output=True, text=True, timeout=None, **NO_CONSOLE)
        except Exception as e:
            return {"ok": False, "error": str(e)}
        if result.returncode != 0:
            return {"ok": False, "cancelled": True}
        out = result.stdout or ""

    paths = [line.strip() for line in out.splitlines() if line.strip()]
    ipas = [x for x in paths if x.lower().endswith(".ipa")]
    if not paths:
        return {"ok": False, "cancelled": True}
    if not ipas:
        return {"ok": False, "error": "Среди выбранного нет файлов .ipa."}
    return {"ok": True, "paths": ipas, "skipped": len(paths) - len(ipas)}


def pick_file_dialog(file_type: str = "ipa") -> dict:
    if IS_WINDOWS:
        return _tk_dialog("open", "Выбери .ipa файл")
    return _pick_file_dialog_mac(file_type)


def _pick_file_dialog_mac(file_type: str = "ipa") -> dict:
    """Opens a native macOS "choose file" dialog and blocks until the user
    picks something or cancels. This is what gives the user a normal Finder
    file browser instead of anything happening in a terminal."""
    # `activate` first: without it this dialog can open BEHIND SideKit's own
    # window (the osascript process isn't frontmost), which looks exactly
    # like the app freezing - the click does nothing visible and the UI is
    # blocked waiting on a dialog nobody can see.
    script = (
        "activate\n"
        'set chosen to choose file with prompt "Выбери .ipa файл" '
        f'of type {{"{file_type}"}}\n'
        "POSIX path of chosen"
    )
    try:
        result = subprocess.run(
            ["osascript", "-e", script], capture_output=True, text=True, timeout=None, **NO_CONSOLE)
        path = result.stdout.strip()
        if result.returncode != 0 or not path:
            return {"ok": False, "cancelled": True}
        return {"ok": True, "path": path}
    except Exception as e:
        return {"ok": False, "error": str(e)}


def pick_save_path_dialog(default_name: str) -> dict:
    if IS_WINDOWS:
        safe_name = (default_name or "app.ipa").strip() or "app.ipa"
        if not safe_name.lower().endswith(".ipa"):
            safe_name += ".ipa"
        return _tk_dialog("save", "Куда сохранить .ipa?", safe_name)
    return _pick_save_path_dialog_mac(default_name)


def _pick_save_path_dialog_mac(default_name: str) -> dict:
    """Native macOS "Save As" dialog - the user picks the exact file (not
    just a folder) the .ipa gets written to, instead of it silently landing
    in some fixed app-managed folder they'd have to go hunting for."""
    safe_name = (default_name or "app.ipa").replace('"', "").strip() or "app.ipa"
    if not safe_name.lower().endswith(".ipa"):
        safe_name += ".ipa"
    default_dir = str(Path.home() / "Downloads")
    script = (
        "activate\n"  # same reason as in pick_file_dialog()
        'set chosen to choose file name with prompt "Куда сохранить .ipa?" '
        f'default name "{safe_name}" default location (POSIX file "{default_dir}")\n'
        "POSIX path of chosen"
    )
    try:
        result = subprocess.run(
            ["osascript", "-e", script], capture_output=True, text=True, timeout=None, **NO_CONSOLE)
        path = result.stdout.strip()
        if result.returncode != 0 or not path:
            return {"ok": False, "cancelled": True}
        return {"ok": True, "path": path}
    except Exception as e:
        return {"ok": False, "error": str(e)}


def reveal_in_finder(path: str) -> dict:
    try:
        if IS_WINDOWS:
            # explorer needs the comma glued to the switch, and it returns a
            # non-zero exit code even when it works - so its result is ignored.
            subprocess.run(["explorer", f"/select,{Path(path)}"], timeout=10, **NO_CONSOLE)
        else:
            subprocess.run(["open", "-R", path], timeout=10, **NO_CONSOLE)
        return {"ok": True}
    except Exception as e:
        return {"ok": False, "error": str(e)}


def move_to_desktop(src: str) -> str | None:
    """Кладёт файл на Рабочий стол. На Маке — руками Finder (у него доступ к
    диску есть всегда), поэтому работает даже если у движка нет «Полного доступа
    к диску». На Windows — обычным переносом. Возвращает путь на столе или None."""
    try:
        src_p = Path(src)
        dst = desktop_dir() / src_p.name
        try:
            shutil.move(str(src_p), str(dst))   # вдруг доступ есть — быстро и без Finder
            return str(dst)
        except Exception:
            if IS_WINDOWS:
                return None
        script = ('set src to POSIX file "%s"\n'
                  'tell application "Finder" to move src to (path to desktop folder) with replacing'
                  % str(src_p))
        subprocess.run(["osascript", "-e", script], capture_output=True, timeout=30, **NO_CONSOLE)
        return str(dst) if dst.exists() else None
    except Exception:
        return None


# ---------------------------------------------------------------------------
# zsign-backed action (only needed for non-App-Store ipas)
# ---------------------------------------------------------------------------

def sign_ipa(ipa_path: str, cert_path: str, cert_password: str, profile_path: str, output_path: str | None) -> dict:
    tool = find_tool("zsign")
    if not tool:
        return {"ok": False, "error": "zsign не установлен"}
    out_path = output_path or str(Path(ipa_path).with_name(Path(ipa_path).stem + "-signed.ipa"))
    cmd = [tool, "-c", cert_path, "-p", cert_password or "", "-m", profile_path, "-o", out_path, ipa_path]
    rc, out, err = run(cmd, timeout=180)
    return {"ok": rc == 0, "path": out_path if rc == 0 else None, "raw": out + err}


# ---------------------------------------------------------------------------
# HTTP server
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Раздача по ссылке (05.11.2026, проверено на телефоне жены). Оригинальный .ipa
# из App Store ставится на айфон по ссылке itms-services без компа и без
# переподписи. При запуске вылетает, пока в App Store не войти под аккаунтом,
# которым .ipa выгружали; после входа работает и после выхода тоже.
#
# Файлы отдаёт ОТДЕЛЬНЫЙ маленький сервер на 127.0.0.1:SHARE_PORT: только
# выбранные .ipa и только по секретному токену в адресе — API самого SideKit
# наружу не выходит. До айфона друга их доводит ssh-туннель на VPS, где Caddy
# с настоящим HTTPS (без него iOS не ставит) пропускает /mac/* в туннель.
# Работает только на машине с ssh-доступом к VPS (Мак Динара), у остальных
# кнопки просто нет. Раздача живёт, пока её не выключили или открыт SideKit.
# ---------------------------------------------------------------------------
SHARE_PORT = 8790
SHARE_HOST = "95-105-28-35.sslip.io"
SHARE_SERVER_IP = "95.105.28.35"
# Мак Динара ходит на сервер своим ssh-доступом (алиас vps) и держит порт 18790
# (адрес /mac/). Все остальные машины — винды семьи и т.п. — ходят ключом
# share_key от пользователя ipashare: ключ на сервере ограничен так, что умеет
# ТОЛЬКО открыть туннель на свой слот 18791-18799 (адрес /pНОМЕР/). Ни команд,
# ни доступа к роботам и другим службам сервера — проверено 05.11.2026.
SHARE_ROOT_SSH = "vps"
SHARE_ROOT_PORT = 18790
SHARE_SLOTS = range(18791, 18800)
SHARE_KEY = LOCK_DIR / "share_key"
SHARE_KNOWN_HOSTS = LOCK_DIR / "share_known_hosts"
# Состояние запроса доступа: pending / approved / denied / revoked. Файла нет,
# а ключ есть — значит ключ выдан вручную (винда BestBrand), это «разрешено».
SHARE_ACCESS_FILE = LOCK_DIR / "share_access.json"
SHARE_FOLDERS_FILE = LOCK_DIR / "share_folders.json"
SHARE_ROOT = Path.home() / "SideKit Раздача"
_share = {"token": None, "items": [], "folder": "", "started": 0, "prefix": ""}
_share_lock = threading.Lock()
_share_server = None
_share_tunnel = None
_share_mode = None                       # None (не проверено) | "" (нет) | "root" | "key"
_share_checking = False                  # идёт фоновая проверка доступа
_share_last_refresh = 0.0
_ipa_meta_cache: dict = {}


def _ssh_exe() -> str | None:
    exe = shutil.which("ssh")
    if not exe and IS_WINDOWS:
        p = Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "OpenSSH" / "ssh.exe"
        exe = str(p) if p.exists() else None
    return exe


def _share_ssh_base() -> list:
    """Начало ssh-команды для туннеля в текущем режиме."""
    if _share_mode == "key":
        return [_ssh_exe(), "-i", str(SHARE_KEY), "-o", "IdentitiesOnly=yes",
                "-o", "StrictHostKeyChecking=accept-new",
                "-o", "UserKnownHostsFile=" + str(SHARE_KNOWN_HOSTS),
                "-o", "BatchMode=yes", "-o", "ConnectTimeout=10",
                "ipashare@" + SHARE_SERVER_IP]
    return [_ssh_exe() or "ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", SHARE_ROOT_SSH]


def _ssh_keygen_exe() -> str | None:
    exe = shutil.which("ssh-keygen")
    if not exe and IS_WINDOWS:
        p = Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "OpenSSH" / "ssh-keygen.exe"
        exe = str(p) if p.exists() else None
    return exe


def _share_request_status() -> str:
    try:
        return str(json.loads(SHARE_ACCESS_FILE.read_text(encoding="utf-8")).get("status") or "")
    except Exception:
        return ""


def _set_share_request_status(status: str) -> None:
    try:
        SHARE_ACCESS_FILE.write_text(json.dumps({"status": status, "at": int(time.time())}),
                                     encoding="utf-8")
    except Exception:
        pass


def _guard_share(path: str, payload: dict | None = None) -> dict:
    import urllib.request
    req = urllib.request.Request(
        GUARD_URL + path, method="POST" if payload is not None else "GET",
        data=None if payload is None else json.dumps(payload).encode("utf-8"),
        headers={"X-Token": RELAY_TOKEN, "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=15) as r:
        return json.loads(r.read().decode("utf-8"))


def _refresh_share_request() -> str:
    """Спрашивает сервер, что решил Динар. Разрешили — включаем раздачу."""
    global _share_mode
    try:
        status = _guard_share("/share/state?id=" + install_id()).get("status") or ""
    except Exception:
        return _share_request_status()
    if status:
        _set_share_request_status(status)
    if status == "approved" and SHARE_KEY.exists():
        _share_mode = "key"
    elif status in ("denied", "revoked") and _share_mode == "key":
        _share_mode = ""
    return status


def share_request() -> dict:
    """Кнопка «Запросить доступ»: делает свой ssh-ключ (закрытая часть не
    покидает компьютер) и отправляет открытую на сервер. Работать начнёт
    только после «Разрешить» у Динара в RemoteKit Console."""
    keygen = _ssh_keygen_exe()
    if not keygen or not _ssh_exe():
        return {"ok": False, "error": "На этом компьютере нет ssh — раздача здесь не получится."}
    if not SHARE_KEY.exists():
        import socket as _s
        r = subprocess.run([keygen, "-q", "-t", "ed25519", "-N", "", "-C",
                            "sidekit-" + re.sub(r"[^A-Za-z0-9-]", "", _s.gethostname())[:30],
                            "-f", str(SHARE_KEY)], capture_output=True, text=True,
                           timeout=30, **NO_CONSOLE)
        if r.returncode != 0 or not SHARE_KEY.exists():
            return {"ok": False, "error": "Не получилось сделать ключ: " + (r.stderr or r.stdout)[-200:]}
        if IS_WINDOWS:
            # ssh на винде откажется от ключа, который могут читать другие пользователи.
            subprocess.run(["icacls", str(SHARE_KEY), "/inheritance:r", "/grant:r",
                            os.environ.get("USERNAME", "") + ":F"],
                           capture_output=True, timeout=20, **NO_CONSOLE)
    try:
        guard_register()                 # сервер должен знать эту установку
        pub = Path(str(SHARE_KEY) + ".pub").read_text(encoding="utf-8").strip()
        res = _guard_share("/share/request", {"install_id": install_id(), "pubkey": pub})
    except Exception as e:
        return {"ok": False, "error": "Сервер не ответил: " + str(e)[:150]}
    if not res.get("ok"):
        return {"ok": False, "error": res.get("error") or "сервер отказал"}
    _set_share_request_status(res.get("status") or "pending")
    _refresh_share_request()
    return share_status()


def _check_share_access() -> None:
    global _share_mode, _share_checking
    try:
        _check_share_access_inner()
    finally:
        _share_checking = False


def _check_share_access_inner() -> None:
    global _share_mode
    mode = ""
    if _ssh_exe():
        if SHARE_KEY.exists():
            req = _share_request_status()
            if req == "pending":
                req = _refresh_share_request()
            mode = "key" if req in ("", "approved") else ""
        elif IS_MAC:
            try:
                r = subprocess.run([_ssh_exe(), "-o", "BatchMode=yes", "-o", "ConnectTimeout=8",
                                    SHARE_ROOT_SSH, "true"],
                                   capture_output=True, timeout=20, **NO_CONSOLE)
                mode = "root" if r.returncode == 0 else ""
            except Exception:
                mode = ""
    _share_mode = mode


def share_available() -> bool:
    """Может ли эта машина раздавать. Проверка (до 20 с) идёт в фоне один раз,
    чтобы не тормозить /api/status; пока идёт — кнопки нет."""
    global _share_mode, _share_checking
    if _share_mode is None:
        _share_mode = ""
        _share_checking = True
        threading.Thread(target=_check_share_access, daemon=True).start()
    return bool(_share_mode)


def share_can_request() -> bool:
    """Показывать ли кнопку раздачи там, где доступа ещё нет: есть ssh и это
    не Мак Динара (у него свой доступ)."""
    return (not _share_checking and _share_mode != "root"
            and bool(_ssh_exe() and _ssh_keygen_exe()))


def _desktop_dir() -> Path:
    """Настоящий Рабочий стол (на винде он бывает в OneDrive)."""
    if IS_WINDOWS:
        try:
            buf = ctypes.create_unicode_buffer(260)
            if ctypes.windll.shell32.SHGetFolderPathW(None, 0x10, None, 0, buf) == 0 and buf.value:
                return Path(buf.value)
        except Exception:
            pass
    return Path.home() / "Desktop"


def share_folders() -> list:
    """Папки с выгруженными .ipa, чья — по имени папки («Радмир Приложения»):
    - каждая подпапка ~/SideKit Раздача;
    - на Рабочем столе — любая папка с .ipa на первом или втором уровне
      (на винде BestBrand они лежат в «Рабочий стол\\iPA-файлы\\<Имя> Приложения»).
      Новая такая папка появляется в раздаче сама.
    На Маке Рабочий стол движку закрыт (macOS проверяет системный Python, а не
    SideKit), поэтому там папки лежат в ~/SideKit Раздача, а на столе — ярлыки.
    Список можно переопределить файлом share_folders.json."""
    def subdirs(base):
        try:
            return [base / n for n in os.listdir(base)
                    if not n.startswith(".") and (base / n).is_dir()]
        except Exception:
            return []

    def has_ipa(d):
        try:
            return any(x.lower().endswith(".ipa") for x in os.listdir(d))
        except PermissionError:
            return True                  # покажем как «нет доступа», а не спрячем
        except Exception:
            return False

    try:
        folders = json.loads(SHARE_FOLDERS_FILE.read_text(encoding="utf-8"))
    except Exception:
        folders = [str(d) for d in subdirs(SHARE_ROOT)]
        for d in subdirs(_desktop_dir()):
            if has_ipa(d):
                folders.append(str(d))
            folders.extend(str(x) for x in subdirs(d) if has_ipa(x))
    out, seen = [], set()
    for f in folders:
        p = Path(f)
        try:
            real = os.path.realpath(p)
        except Exception:
            real = str(p)
        if real in seen:
            continue
        seen.add(real)
        # os.listdir, а не glob: glob при запрете macOS молча отдаёт пустоту.
        try:
            if p.is_dir():
                n = sum(1 for x in os.listdir(p) if x.lower().endswith(".ipa"))
                out.append({"path": str(p), "name": p.name, "count": n})
        except PermissionError:
            out.append({"path": str(p), "name": p.name, "count": None})
    return sorted(out, key=lambda f: f["name"].lower())


def _share_ipa_meta(path: Path) -> dict:
    """Что за приложение и, главное, ПОД КАКИМ Apple ID его выгружали: другу
    нужно войти именно в этот аккаунт, иначе приложение так и будет вылетать."""
    import plistlib
    import zipfile
    st = path.stat()
    key = (str(path), st.st_mtime, st.st_size)
    if key in _ipa_meta_cache:
        return _ipa_meta_cache[key]
    meta = {"file": path.name, "title": path.stem, "size": st.st_size,
            "bundle_id": "", "version": "", "account": ""}
    try:
        with zipfile.ZipFile(path) as z:
            if "iTunesMetadata.plist" in z.namelist():
                md = plistlib.loads(z.read("iTunesMetadata.plist"))
                acc = (md.get("com.apple.iTunesStore.downloadInfo") or {}).get("accountInfo") or {}
                meta["bundle_id"] = md.get("softwareVersionBundleId") or ""
                meta["version"] = str(md.get("bundleShortVersionString") or "")
                meta["account"] = md.get("apple-id") or md.get("userName") or acc.get("AppleID") or ""
        if not meta["bundle_id"] or not meta["version"]:
            ident = _read_ipa_identity(path) or {}
            meta["bundle_id"] = meta["bundle_id"] or ident.get("bundle_id", "")
            meta["version"] = meta["version"] or ident.get("version", "")
    except Exception as e:
        meta["error"] = str(e)[:120]
    _ipa_meta_cache[key] = meta
    return meta


def share_list(folder: str) -> dict:
    if folder not in {f["path"] for f in share_folders()}:
        return {"ok": False, "error": "Нет такой папки"}
    try:
        files = sorted((Path(folder) / x for x in os.listdir(folder) if x.lower().endswith(".ipa")),
                       key=lambda p: p.name.lower())
        apps = [_share_ipa_meta(p) for p in files]
    except PermissionError:
        return {"ok": False, "error": "macOS не даёт SideKit читать эту папку. Разреши доступ: "
                "Системные настройки → Конфиденциальность и безопасность → Полный доступ к диску "
                "→ «+» → SideKit, затем перезапусти SideKit."}
    return {"ok": True, "folder": folder, "apps": apps}


def _share_page(token: str, items: list, prefix: str) -> str:
    import html
    rows = []
    for i, it in enumerate(items):
        url = f"itms-services://?action=download-manifest&url={prefix}/{token}/{i}.plist"
        rows.append(f'<a class="b" href="{html.escape(url)}">{html.escape(it["title"])}'
                    f'<small>{html.escape(it.get("version") or "")} · {it["size"] / 1e6:.0f} МБ</small></a>')
    return ("<!DOCTYPE html><html><head><meta charset='utf-8'>"
            "<meta name='viewport' content='width=device-width,initial-scale=1'>"
            "<title>Установка приложений</title><style>"
            "body{font-family:-apple-system,sans-serif;margin:20px;font-size:17px;background:#f5f5f7}"
            "h2{margin:4px 0 6px}.n{color:#666;font-size:14px;margin-bottom:14px}"
            ".b{display:block;padding:15px 16px;margin:10px 0;background:#0a84ff;color:#fff;"
            "border-radius:14px;text-decoration:none;font-weight:600}"
            ".b small{display:block;font-weight:400;opacity:.85;font-size:13px;margin-top:2px}"
            "</style></head><body><h2>Установка приложений</h2>"
            "<div class='n'>Открывать в Safari. Нажмите на приложение → «Установить».</div>"
            + "".join(rows) + "</body></html>")


def _share_manifest(token: str, i: int, it: dict, prefix: str) -> str:
    from xml.sax.saxutils import escape
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'
            '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" '
            '"http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n'
            '<plist version="1.0"><dict><key>items</key><array><dict>'
            '<key>assets</key><array><dict><key>kind</key><string>software-package</string>'
            f'<key>url</key><string>{prefix}/{token}/{i}.ipa</string></dict></array>'
            '<key>metadata</key><dict>'
            f'<key>bundle-identifier</key><string>{escape(it.get("bundle_id") or "")}</string>'
            f'<key>bundle-version</key><string>{escape(it.get("version") or "1.0")}</string>'
            '<key>kind</key><string>software</string>'
            f'<key>title</key><string>{escape(it["title"])}</string>'
            '</dict></dict></array></dict></plist>')


class _ShareHandler(BaseHTTPRequestHandler):
    """Отдаёт наружу ТОЛЬКО текущую раздачу: страницу, манифесты и выбранные
    .ipa по номеру. Без верного токена — 404, файлы вне списка недоступны."""
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass

    def _plain(self, code, text, ctype="text/plain; charset=utf-8", head=False):
        body = text.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if not head:
            self.wfile.write(body)

    def _plain_bytes(self, code, body: bytes, ctype, head=False):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if not head:
            self.wfile.write(body)

    def do_HEAD(self):
        self._serve(head=True)

    def do_GET(self):
        self._serve(head=False)

    def do_POST(self):
        self._serve(head=False, method="POST")

    def do_DELETE(self):
        self._serve(head=False, method="DELETE")

    def _serve(self, head, method=None):
        try:
            parts = self.path.split("?")[0].strip("/").split("/")
            if parts[0] == "m":
                return _MobileRoutes(self, _share_prefix).handle(
                    method or ("HEAD" if head else "GET"), [p for p in parts[1:] if p], head)
            if method:
                return self._plain(405, "Не поддерживается")
            with _share_lock:
                token, items, prefix = _share["token"], list(_share["items"]), _share["prefix"]
            if not token or parts[0] != token:
                return self._plain(404, "Раздача выключена или ссылка устарела.", head=head)
            if len(parts) == 1:
                return self._plain(200, _share_page(token, items, prefix), "text/html; charset=utf-8", head)
            m = re.fullmatch(r"(\d+)\.(plist|ipa)", parts[1]) if len(parts) == 2 else None
            if not m or int(m.group(1)) >= len(items):
                return self._plain(404, "Не найдено", head=head)
            i = int(m.group(1))
            if m.group(2) == "plist":
                return self._plain(200, _share_manifest(token, i, items[i], prefix), "text/xml; charset=utf-8", head)
            self._send_file(Path(items[i]["path"]), head)
        except (ConnectionError, TimeoutError):
            pass
        except Exception as e:
            remember_error("раздача: запрос", type(e).__name__ + ": " + str(e)[:200])
            try:
                self._plain(500, "Ошибка SideKit")
            except Exception:
                pass

    def _send_file(self, path: Path, head: bool) -> int:
        """Отдаёт файл (с докачкой по Range). Возвращает, до какого байта дошли."""
        size = path.stat().st_size
        start, end = 0, size - 1
        m = re.fullmatch(r"bytes=(\d*)-(\d*)", self.headers.get("Range", "").strip())
        if m and (m.group(1) or m.group(2)):
            if m.group(1):
                start = int(m.group(1))
                end = int(m.group(2)) if m.group(2) else size - 1
            else:
                start = max(0, size - int(m.group(2)))
            end = min(end, size - 1)
            if start > end:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{size}")
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self.send_response(206)
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        else:
            self.send_response(200)
        length = end - start + 1
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(length))
        self.send_header("Accept-Ranges", "bytes")
        self.end_headers()
        if head:
            return 0
        with open(path, "rb") as fh:
            fh.seek(start)
            left = length
            try:
                while left > 0:
                    chunk = fh.read(min(1024 * 1024, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
            except (ConnectionError, TimeoutError):
                pass
        return start + (length - left)


def share_status() -> dict:
    with _share_lock:
        token, items = _share["token"], list(_share["items"])
        folder, started, prefix = _share["folder"], _share["started"], _share["prefix"]
    active = bool(token) and _share_tunnel is not None and _share_tunnel.poll() is None
    request = ""
    if SHARE_KEY.exists() and _share_mode != "root":
        request = _share_request_status()
        # Сверяемся с сервером: ждём разрешения — или проверяем, не отозвали
        # ли уже выданное (не чаще раза в 30 с; файла нет = ключ выдан вручную).
        global _share_last_refresh
        if request and (request == "pending" or time.time() - _share_last_refresh > 30):
            _share_last_refresh = time.time()
            request = _refresh_share_request()
    return {"ok": True, "available": share_available(), "active": active,
            "can_request": share_can_request(), "request": request,
            "url": f"{prefix}/{token}/" if active else "",
            "folder": folder if active else "", "started": started if active else 0,
            "apps": [{"title": it["title"], "version": it["version"], "account": it["account"]}
                     for it in items] if active else []}


_transport_lock = threading.Lock()
_share_prefix = ""


def _ensure_share_transport() -> tuple:
    """Сервер раздачи и туннель — общие для раздачи .ipa и мобильной раздачи.
    Возвращает (получилось, публичный адрес, ошибка)."""
    global _share_server, _share_tunnel, _share_prefix
    with _transport_lock:
        if _share_server is None:
            try:
                _share_server = ThreadingHTTPServer(("127.0.0.1", SHARE_PORT), _ShareHandler)
            except OSError as e:
                return False, "", f"порт {SHARE_PORT} занят: {e}"
            _share_server.daemon_threads = True
            threading.Thread(target=_share_server.serve_forever, daemon=True).start()
        if _share_tunnel is None or _share_tunnel.poll() is not None:
            tunnel, prefix, err = _start_tunnel(_share_prefix)
            if tunnel is None:
                if "Permission denied" in err and _share_mode == "key":
                    # Сервер не принял ключ — значит доступ отозвали или не дали.
                    if _refresh_share_request() != "approved":
                        return False, "", ("доступ к раздаче с этого компьютера отозван. "
                                           "Можно запросить снова.")
                remember_error("раздача по ссылке", err or "туннель не поднялся")
                return False, "", err or "сервер не ответил"
            _share_tunnel, _share_prefix = tunnel, prefix
        return True, _share_prefix, ""


def _release_share_transport() -> None:
    """Туннель гасим, только когда не раздаётся ни .ipa, ни мобильная."""
    global _share_tunnel
    with _share_lock:
        folder_active = bool(_share["token"])
    if folder_active or mobile_active():
        return
    with _transport_lock:
        tunnel, _share_tunnel = _share_tunnel, None
    if tunnel is not None and tunnel.poll() is None:
        tunnel.terminate()
        try:
            tunnel.wait(timeout=5)
        except Exception:
            tunnel.kill()


def share_stop() -> dict:
    with _share_lock:
        _share.update(token=None, items=[], folder="", started=0, prefix="")
    _release_share_transport()
    return {"ok": True, "active": False}


# ---------------------------------------------------------------------------
# Мобильная раздача: клиент открывает ссылку в Safari на своём iPhone, сам
# входит в свой Apple ID (пароль и код шифруются в Safari ключом этой машины),
# находит в базе SideKit удалённое из App Store приложение и ставит его по
# ссылке itms-services. Вход, лицензию и скачивание делает движок
# sidekit-pilot (ipatool 2.8.1 с эмуляцией Apple) здесь, на этой машине.
# Наружу всё идёт тем же туннелем, что и раздача .ipa по ссылке: /m/ рядом.
# Пароль не пишется на диск и в журналы; сохраняется только «паспорт
# устройства» Apple (не связан с аккаунтом) — с ним повторные входы быстрее.
# ---------------------------------------------------------------------------
MOBILE_DIR = LOCK_DIR / "mobile"
MOBILE_MAX_JOBS = 3                      # одновременно входящих клиентов
MOBILE_SIGNIN_LIMIT = 12 * 60            # от входа до готового файла
MOBILE_IDLE_LIMIT = 20 * 60              # вошёл и ничего не делает
MOBILE_PACKAGE_LIFETIME = 45 * 60        # готовый файл ждёт установки
PILOT_SHA = {
    # отпечатки распакованных движков (сборка из ~/sidekit-src/ipatool)
    # pilot2 = то же + полка SideKit
    "sidekit-pilot3-darwin": "37c268b2d8baed192e9336b2498abeec244d85d9cdae4fa1bfa9d63e0f76d780",
    "sidekit-pilot3-windows-amd64.exe": "9853f1eef52fff482383697061474d5c01babba077bd317b80ff2e961f84fd66",
    "sidekit-pilot3-windows-arm64.exe": "48ddcce274386de611faf776d477db573f4e95dc355a51d3363f179e9df7e1b5",
}


def _pilot_asset() -> str:
    if IS_WINDOWS:
        arm = "ARM64" in (os.environ.get("PROCESSOR_ARCHITECTURE", "") +
                          os.environ.get("PROCESSOR_ARCHITEW6432", "")).upper()
        return "sidekit-pilot3-windows-" + ("arm64" if arm else "amd64") + ".exe"
    return "sidekit-pilot3-darwin"


_pilot_lock = threading.Lock()


def ensure_pilot() -> Path | None:
    """Движок мобильной раздачи: из комплекта программы или докачанный с
    зеркала (VPS, затем GitHub) со сверкой отпечатка — как рабочий ipatool."""
    name = _pilot_asset()
    bundled = BIN_DIR / name
    if bundled.is_file() and os.access(bundled, os.X_OK):
        return bundled
    want = PILOT_SHA.get(name, "")
    dst = USER_BIN_DIR / name
    import hashlib, gzip
    with _pilot_lock:
        if dst.is_file() and want:
            try:
                if hashlib.sha256(dst.read_bytes()).hexdigest() == want:
                    return dst
            except Exception:
                pass
        if not want:
            return None
        last_err = ""
        for url in (GUARD_URL + "/bin/" + name + ".gz", UPDATE_BASE + name + ".gz"):
            try:
                data = gzip.decompress(_fetch(url, timeout=600))
                if hashlib.sha256(data).hexdigest() != want:
                    last_err = "отпечаток не совпал (" + url.split("//", 1)[-1][:40] + ")"
                    continue
                USER_BIN_DIR.mkdir(parents=True, exist_ok=True)
                tmp = dst.with_name(dst.name + ".part")
                tmp.write_bytes(data)
                if not IS_WINDOWS:
                    os.chmod(tmp, 0o755)
                tmp.replace(dst)
                return dst
            except Exception as e:
                last_err = str(e)[:120]
        remember_error("мобильная раздача: докачка движка", last_err or "нет источника")
        return None


def _mobile_log(text: str) -> None:
    """Журнал без личных данных: этапы, время, исходы. Для отчёта и отладки."""
    try:
        MOBILE_DIR.mkdir(parents=True, exist_ok=True)
        log = MOBILE_DIR / "mobile.log"
        if log.exists() and log.stat().st_size > 512 * 1024:
            log.replace(MOBILE_DIR / "mobile.old.log")
        with open(log, "a", encoding="utf-8") as fh:
            fh.write(time.strftime("%d.%m %H:%M:%S ") + text + "\n")
    except Exception:
        pass


class _MobileJob:
    def __init__(self, owner: str):
        import uuid
        self.id = str(uuid.uuid4())
        self.owner = owner
        self.folder = Path(tempfile.mkdtemp(prefix="job-", dir=str(MOBILE_DIR / "jobs")))
        self.proc = None
        self.state = "starting"
        self.stage = ""
        self.notice = ""
        self.checked = self.total = 0
        self.selected = None                 # приложение, которое качаем сейчас
        self.packages = []                   # готовые файлы этой сессии
        self.pilot_waiting = False           # движок ждёт следующий выбор
        self.closed = False
        self.started = time.monotonic()
        self.touched = time.monotonic()
        self.phase_started = time.monotonic()
        self.lock = threading.Lock()

    def send(self, obj: dict) -> bool:
        try:
            self.proc.stdin.write((json.dumps(obj) + "\n").encode("utf-8"))
            self.proc.stdin.flush()
            return True
        except Exception:
            return False

    def kill(self):
        try:
            if self.proc and self.proc.poll() is None:
                self.proc.kill()
        except Exception:
            pass

    def dispose(self):
        self.kill()
        shutil.rmtree(self.folder, ignore_errors=True)


_mobile = {"invite": None, "session_key": None, "rsa": None, "public_key": None,
           "prep": "pending", "started": 0.0}
_mobile_jobs: dict = {}
_mobile_lock = threading.Lock()

_MOBILE_STAGE = re.compile(r"^SideKit login stage (machine-identity|authentication-bag|machine-proof|"
                           r"account-authentication|store-provisioning-(?:key|request|proof)) at")
_MOBILE_FAIL = {"input": "проверьте данные входа", "login": "Apple не подтвердила вход",
                "setup": "движок не завершил работу", "license": "Apple не подтвердила лицензию",
                "package": "Apple не выдала файл", "catalog-error": "не удалось проверить в App Store",
                "timeout": "истекло время"}


def mobile_active() -> bool:
    return bool(_mobile["invite"])


def _mobile_hash(token: str) -> str:
    import hashlib
    return hashlib.sha256(token.encode()).hexdigest()


def _mobile_seal(nonce: str) -> str:
    import hmac, hashlib
    return nonce + hmac.new(_mobile["session_key"], nonce.encode(), hashlib.sha256).hexdigest()[:32]


def _mobile_session_ok(token: str) -> bool:
    import hmac
    return (bool(_mobile["session_key"]) and isinstance(token, str)
            and re.fullmatch(r"[a-f0-9]{64}", token or "") is not None
            and hmac.compare_digest(token, _mobile_seal(token[:32])))


def _mobile_make_key() -> None:
    """Ключ для шифрования пароля в Safari. Нет библиотеки cryptography —
    Safari шлёт данные как есть, их защищает только HTTPS."""
    try:
        from cryptography.hazmat.primitives.asymmetric import rsa
        from cryptography.hazmat.primitives import serialization
        import base64
        key = rsa.generate_private_key(public_exponent=65537, key_size=2048)
        der = key.public_key().public_bytes(serialization.Encoding.DER,
                                            serialization.PublicFormat.SubjectPublicKeyInfo)
        _mobile["rsa"], _mobile["public_key"] = key, base64.b64encode(der).decode()
    except Exception:
        _mobile["rsa"], _mobile["public_key"] = None, None


def _mobile_open(body, token: str, operation: str):
    """Расшифровывает вход/код из Safari (RSA-OAEP + AES-GCM, как в WebCrypto)."""
    if _mobile["rsa"] is None:
        return body if isinstance(body, dict) else None
    try:
        import base64
        from cryptography.hazmat.primitives.asymmetric import padding
        from cryptography.hazmat.primitives import hashes
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
        wrapped = base64.b64decode(body["wrappedKey"])
        nonce = base64.b64decode(body["nonce"])
        data = base64.b64decode(body["ciphertext"])
        if len(data) > 10000 or len(nonce) != 12:
            return None
        secret = _mobile["rsa"].decrypt(wrapped, padding.OAEP(
            mgf=padding.MGF1(hashes.SHA256()), algorithm=hashes.SHA256(), label=None))
        plain = AESGCM(secret).decrypt(nonce, data, (token + "\n" + operation).encode())
        return json.loads(plain.decode("utf-8"))
    except Exception:
        return None


def _mobile_prepare() -> None:
    """Прогрев движка (общедоступные файлы Apple, эмулятор) без аккаунта."""
    exe = ensure_pilot()
    if exe is None:
        _mobile["prep"] = "failed"
        return
    try:
        r = subprocess.run([str(exe), "--prepare"], env=_pilot_env(MOBILE_DIR), capture_output=True,
                           timeout=9 * 60, **NO_CONSOLE)
        _mobile["prep"] = "ready" if r.returncode == 0 else "failed"
    except Exception as e:
        _mobile["prep"] = "failed"
        remember_error("мобильная раздача: прогрев", str(e)[:200])
    _mobile_log("прогрев: " + _mobile["prep"])


def _pilot_env(tmp: Path) -> dict:
    env = dict(os.environ)
    for k in list(env):
        if k.upper().startswith(("SIDEKIT_", "PYTHON")):
            env.pop(k, None)
    env.update({"TMPDIR": str(tmp), "TMP": str(tmp), "TEMP": str(tmp), "GOMEMLIMIT": "400MiB",
                "SIDEKIT_STATE_FILE": str(MOBILE_DIR / "machine-state.json"),
                "SIDEKIT_SHELF_DIR": str(SHELF_DIR),
                "SIDEKIT_TIMINGS": str(MOBILE_DIR / "timings.log")})
    return env


def mobile_share_start() -> dict:
    """Кнопка «Раздать удалённые приложения»: поднимает туннель, готовит
    движок и выдаёт ссылку, проверенную снаружи."""
    import secrets
    if not share_available():
        return {"ok": False, "error": "У этого компьютера нет доступа к раздаче по ссылке. "
                "Нажмите «📤 Раздача по ссылке» → «Запросить доступ»."}
    if ensure_pilot() is None:
        return {"ok": False, "error": "Не удалось скачать движок мобильной раздачи. "
                "Проверьте интернет и попробуйте снова."}
    ok, prefix, err = _ensure_share_transport()
    if not ok:
        return {"ok": False, "error": "Не удалось включить раздачу: " + err}
    with _mobile_lock:
        if not _mobile["invite"]:
            (MOBILE_DIR / "jobs").mkdir(parents=True, exist_ok=True)
            for old in (MOBILE_DIR / "jobs").iterdir():          # хвосты прошлого запуска
                shutil.rmtree(old, ignore_errors=True)
            _mobile_make_key()
            _mobile.update(invite=secrets.token_hex(32), session_key=secrets.token_bytes(32),
                           started=time.time())
            if _mobile["prep"] != "ready":
                _mobile["prep"] = "preparing"
                threading.Thread(target=_mobile_prepare, daemon=True).start()
            threading.Thread(target=_mobile_reaper, daemon=True).start()
            _mobile_log("раздача включена, " + prefix)
        invite = _mobile["invite"]
    base = prefix + "/m/"
    err = ""
    for _ in range(10):                  # проверяем всю цепочку снаружи
        try:
            if b"sidekit-mobile" in _fetch(base, timeout=6):
                return {"ok": True, "link": base + "#share=" + invite, "encrypted": bool(_mobile["rsa"])}
        except Exception as e:
            err = str(e)[:200]
        time.sleep(1)
    mobile_share_stop()
    remember_error("мобильная раздача", err or "страница не открылась снаружи")
    return {"ok": False, "error": "Ссылка не открылась снаружи: " + (err or "сервер не ответил")}


def mobile_share_stop() -> dict:
    if not mobile_active():
        return {"ok": True}
    with _mobile_lock:
        _mobile.update(invite=None, session_key=None, rsa=None, public_key=None)
        jobs = list(_mobile_jobs.values())
        _mobile_jobs.clear()
    for job in jobs:
        job.dispose()
    _release_share_transport()
    _mobile_log("раздача выключена")
    return {"ok": True}


def mobile_share_status() -> dict:
    with _mobile_lock:
        jobs = list(_mobile_jobs.values())
    return {"ok": True, "active": mobile_active(), "prep": _mobile["prep"],
            "clients": len([j for j in jobs if not j.closed]),
            "ready": sum(len(j.packages) for j in jobs)}


def _mobile_reaper() -> None:
    """Снимает брошенные входы и просроченные файлы."""
    last_ok, failures = None, 0
    while mobile_active():
        time.sleep(20)
        if _share_tunnel is None or _share_tunnel.poll() is not None:
            ok, _, err = _ensure_share_transport()       # связь моргнула — поднимаем туннель
            if ok != last_ok or not ok and failures in (0, 15):
                _mobile_log("туннель переподнят" if ok else "туннель не поднялся: " + err[:120])
            failures = 0 if ok else failures + 1
            last_ok = ok
        now = time.monotonic()
        with _mobile_lock:
            jobs = list(_mobile_jobs.values())
        for job in jobs:
            with job.lock:
                busy = job.state in ("starting", "code", "catalog", "download", "transfer")
                limit = (MOBILE_SIGNIN_LIMIT if busy else
                         MOBILE_PACKAGE_LIFETIME if job.packages else MOBILE_IDLE_LIMIT)
                expired = now - (job.phase_started if busy else job.touched) > limit
                if expired and not job.closed and busy:
                    job.state = "timeout"
                    _mobile_log(f"{job.id[:8]} истекло время на этапе")
                    job.kill()
                    job.touched = now
                    continue
                gone = expired and (job.closed or not busy)
            if gone:
                with _mobile_lock:
                    _mobile_jobs.pop(job.id, None)
                job.dispose()


def _mobile_watch(job: _MobileJob) -> None:
    """Читает ответы движка (по строке JSON) и ведёт состояние сессии."""
    def stages():
        for raw in job.proc.stderr:
            m = _MOBILE_STAGE.match(raw.decode("utf-8", "replace"))
            if m:
                with job.lock:
                    if job.state == "starting":
                        job.stage = m.group(1)
    threading.Thread(target=stages, daemon=True).start()
    for raw in job.proc.stdout:
        line = raw.decode("utf-8", "replace").strip()
        if not line.startswith('{"state":') or len(line) > 512000:
            continue
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        st = msg.get("state")
        with job.lock:
            if job.state in ("timeout", "cancelled"):
                continue
            took = time.monotonic() - job.phase_started
            if st == "code":
                _mobile_log(f"{job.id[:8]} код запрошен через {took:.1f} с")
                job.state, job.phase_started = "code", time.monotonic()
            elif st == "browse":
                if job.state in ("starting", "code"):
                    _mobile_log(f"{job.id[:8]} вход выполнен через {took:.1f} с")
                elif job.selected:
                    _mobile_log(f"{job.id[:8]} отказ «{job.selected['name']}»: {msg.get('notice') or '?'} "
                                f"через {took:.1f} с")
                    if msg.get("notice") in _MOBILE_FAIL:
                        remember_error("мобильная раздача", f"«{job.selected['name']}» "
                                       f"({job.selected['id']}): " + _MOBILE_FAIL[msg['notice']])
                job.pilot_waiting = True
                job.notice = msg.get("notice") or ""
                job.selected = None
                if job.state != "ready":         # готовый файл остаётся на экране
                    job.state = "browse"
                job.touched = job.phase_started = time.monotonic()
            elif st == "ready":
                f = Path(str(msg.get("file") or ""))
                ver, bundle = str(msg.get("version") or ""), str(msg.get("bundle") or "")
                if (job.selected and f.is_file() and f.parent == job.folder
                        and re.fullmatch(r"[0-9A-Za-z._-]{1,60}", ver)
                        and re.fullmatch(r"[A-Za-z0-9.-]{1,255}", bundle)):
                    job.packages.append({"file": f, "size": f.stat().st_size, "version": ver,
                                         "bundle": bundle, "name": job.selected["name"],
                                         "served": 0, "manifest": False})
                    job.state = "ready"
                    _mobile_log(f"{job.id[:8]} готово «{job.selected['name']}» "
                                f"{f.stat().st_size / 1e6:.0f} МБ за {took:.1f} с")
                    job.selected = None
                else:
                    job.state = "package"
            elif st == "catalog":
                job.state = "catalog"
                job.checked, job.total = int(msg.get("checked") or 0), int(msg.get("total") or 0)
            elif st in ("download", "transfer"):
                job.state = st
            elif st in _MOBILE_FAIL:
                job.state = st
    job.proc.wait()
    with job.lock:
        if not mobile_active() or job.state == "cancelled":
            job.closed = True              # раздачу выключили — это не сбой
            return
        job.closed = True
        job.pilot_waiting = False
        if job.state in ("starting", "code", "catalog", "download", "transfer", "browse"):
            job.state = "setup" if job.proc.returncode else "ended"
        if job.state in _MOBILE_FAIL:
            _mobile_log(f"{job.id[:8]} завершено: {job.state}")
            if job.state not in ("input",):
                remember_error("мобильная раздача", _MOBILE_FAIL[job.state])
        job.touched = time.monotonic()


# Удалённые из App Store приложения, которых может не быть в общей базе,
# и как их называют люди (в базе Т-Банк записан как «Tinkoff»).
MOBILE_EXTRA_APPS = {
    "ru.sberbank.onlineiphone": {"item_id": 492224193, "name": "Сбербанк Онлайн"},
}
MOBILE_ALIASES = {
    "ru.sberbank.onlineiphone": ("сбер", "сбербанк", "sber", "sberbank"),
    "ru.tcsbank.mobileclient": ("т-банк", "т банк", "тбанк", "тинькофф", "тинькоф", "тиньков",
                                "tinkoff", "t-bank", "tbank"),
    "com.alfabank.app": ("альфа", "альфабанк", "alfa"),
    "ru.raiffeisenbank.rconnect": ("райф", "райффайзен", "райфайзен", "raiffeisen"),
    "ru.letobank.Prometheus": ("почта банк", "почтабанк"),
    "ru.otpbank.mobile": ("отп", "otp"),
    "ru.bankuralsib.mb.iphone": ("уралсиб", "uralsib"),
}


def _mobile_catalog() -> list:
    try:
        known = dict(load_known_apps())
    except Exception:
        known = {}
    for bundle, info in MOBILE_EXTRA_APPS.items():
        known.setdefault(bundle, info)
    out = []
    for bundle, info in known.items():
        try:
            item = int(info.get("item_id") or 0)
        except (TypeError, ValueError):
            continue
        if item > 0 and re.fullmatch(r"[A-Za-z0-9.\-]{1,255}", bundle or ""):
            out.append({"id": item, "bundle": bundle, "name": str(info.get("name") or bundle)[:120]})
    return out


def _mobile_norm(s: str) -> str:
    return s.lower().replace("ё", "е").strip()


def _mobile_search(query: str) -> list:
    q = _mobile_norm(query)
    if len(q) < 2:
        return []
    words = q.split()
    hits = []
    for app in _mobile_catalog():
        name = _mobile_norm(app["name"])
        hay = name + " " + app["bundle"].lower()
        alias = any(a.startswith(q) or q.startswith(a)
                    for a in MOBILE_ALIASES.get(app["bundle"], ()))
        pri = (4 if alias or str(app["id"]) == q or name == q else 2 if name.startswith(q)
               else 1 if all(w in hay for w in words) else 0)
        if pri:
            hits.append((pri, app))
    hits.sort(key=lambda h: (-h[0], h[1]["name"]))
    return [{"id": a["id"], "name": a["name"], "icon": (ICONS_DIR / (a["bundle"] + ".png")).is_file()}
            for _, a in hits[:15]]


def _mobile_manifest(job: _MobileJob, n: int, base: str) -> str:
    from xml.sax.saxutils import escape
    p = job.packages[n]
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'
            '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" '
            '"http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n'
            '<plist version="1.0"><dict><key>items</key><array><dict>'
            '<key>assets</key><array><dict><key>kind</key><string>software-package</string>'
            f'<key>url</key><string>{escape(base)}/api/install/{job.id}/{n}/app.ipa</string></dict></array>'
            '<key>metadata</key><dict>'
            f'<key>bundle-identifier</key><string>{escape(p["bundle"])}</string>'
            f'<key>bundle-version</key><string>{escape(p["version"])}</string>'
            '<key>kind</key><string>software</string>'
            f'<key>title</key><string>{escape(p["name"])}</string>'
            '</dict></dict></array></dict></plist>')


def _mobile_job_view(job: _MobileJob, base: str) -> dict:
    with job.lock:
        job.touched = time.monotonic()
        out = {"state": job.state, "more": job.pilot_waiting and not job.closed}
        if job.state == "starting" and job.stage:
            out["stage"] = job.stage
        if job.state == "browse" and job.notice:
            out["notice"] = job.notice
        if job.state == "catalog":
            out.update(checked=job.checked, total=job.total)
        out["packages"] = [{"name": p["name"], "size": p["size"], "served": p["served"],
                            "manifest": p["manifest"],
                            "install": "itms-services://?action=download-manifest&url="
                                       + f"{base}/api/install/{job.id}/{i}/manifest.plist"}
                           for i, p in enumerate(job.packages)]
        return out


class _MobileRoutes:
    """Обработка /m/... внутри сервера раздачи (_ShareHandler)."""

    def __init__(self, handler, prefix: str):
        self.h = handler
        self.base = prefix + "/m"

    def json(self, obj, code=200):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        h = self.h
        h.send_response(code)
        h.send_header("Content-Type", "application/json; charset=utf-8")
        h.send_header("Content-Length", str(len(body)))
        h.send_header("Cache-Control", "no-store")
        h.end_headers()
        h.wfile.write(body)

    def status(self, code):
        h = self.h
        h.send_response(code)
        h.send_header("Content-Length", "0")
        h.send_header("Cache-Control", "no-store")
        h.end_headers()

    def body(self):
        try:
            n = int(self.h.headers.get("Content-Length") or 0)
            if n > 12 * 1024:
                return None
            return json.loads(self.h.rfile.read(n).decode("utf-8")) if n else {}
        except Exception:
            return None

    def own_job(self, jid, token):
        with _mobile_lock:
            job = _mobile_jobs.get(jid)
        return job if job and job.owner == _mobile_hash(token) else None

    def handle(self, method: str, parts: list, head: bool = False):
        h = self.h
        if not mobile_active():
            return h._plain(404, "Раздача выключена или ссылка устарела.", head=head)
        if parts in ([], ["index.html"]):
            return h._plain(200, MOBILE_PAGE, "text/html; charset=utf-8", head)
        if parts == ["app.js"]:
            return h._plain(200, MOBILE_JS, "text/javascript; charset=utf-8", head)
        if parts == ["app.css"]:
            return h._plain(200, MOBILE_CSS, "text/css; charset=utf-8", head)
        if not parts or parts[0] != "api":
            return self.status(404)
        api = parts[1:]
        # Установка: iOS приходит без токена, по номеру сессии (UUID).
        if len(api) == 4 and api[0] == "install" and method in ("GET", "HEAD"):
            with _mobile_lock:
                job = _mobile_jobs.get(api[1])
            n = int(api[2]) if api[2].isdigit() else -1
            if not job or not 0 <= n < len(job.packages):
                return self.status(404)
            if api[3] == "manifest.plist":
                with job.lock:
                    job.packages[n]["manifest"] = True
                    job.touched = time.monotonic()
                return h._plain(200, _mobile_manifest(job, n, self.base), "text/xml; charset=utf-8", head)
            if api[3] == "app.ipa":
                pkg = job.packages[n]
                began = time.monotonic()
                rng = h.headers.get("Range") or ""
                if not head:
                    _mobile_log(f"{job.id[:8]} iPhone начал качать «{pkg['name']}» {rng}".rstrip())
                sent = h._send_file(pkg["file"], head)
                if not head:
                    took = max(time.monotonic() - began, 0.1)
                    start = int(re.match(r"bytes=(\d*)", rng).group(1) or 0) if rng.startswith("bytes=") else 0
                    got = max(0, (sent or 0) - start)
                    _mobile_log(f"{job.id[:8]} передано {got / 1e6:.0f} из {pkg['size'] / 1e6:.0f} МБ "
                                f"за {took:.0f} с ({got / took / 1e6:.1f} МБ/с)"
                                + ("" if (sent or 0) >= pkg["size"] else " — оборвалось"))
                with job.lock:
                    pkg["served"] = max(pkg["served"], sent or 0)
                    job.touched = time.monotonic()
                return None
            return self.status(404)
        if len(api) == 2 and api[0] == "icon" and api[1].isdigit():
            app = next((a for a in _mobile_catalog() if str(a["id"]) == api[1]), None)
            icon = ICONS_DIR / (app["bundle"] + ".png") if app else None
            if icon and icon.is_file():
                return h._plain_bytes(200, icon.read_bytes(), "image/png", head)
            return self.status(404)
        if api == ["activate"] and method == "POST":
            import hmac, secrets
            body = self.body() or {}
            invite = body.get("invite") if isinstance(body.get("invite"), str) else ""
            if not hmac.compare_digest(invite, _mobile["invite"] or "-"):
                return self.status(401)
            return self.json({"token": _mobile_seal(secrets.token_hex(16))})
        token = h.headers.get("X-Access-Token") or ""
        if not _mobile_session_ok(token):
            return self.status(401)
        if api == ["access"]:
            return self.status(204)
        if api == ["credentials"]:
            return self.json({"publicKey": _mobile["public_key"]}) if _mobile["public_key"] else self.status(404)
        if api == ["search"]:
            from urllib.parse import urlparse, parse_qs
            q = (parse_qs(urlparse(h.path).query).get("q") or [""])[0][:100]
            return self.json(_mobile_search(q))
        if api == ["start"] and method == "POST":
            creds = _mobile_open(self.body(), token, "/start") or {}
            email, password = creds.get("email"), creds.get("password")
            if not (isinstance(email, str) and 3 <= len(email) <= 254
                    and isinstance(password, str) and 0 < len(password) <= 1024):
                return self.status(400)
            if _mobile["prep"] != "ready":
                return self.status(503)
            with _mobile_lock:
                busy = [j for j in _mobile_jobs.values() if not j.closed]
                if len(busy) >= MOBILE_MAX_JOBS:
                    return self.status(409)
                job = _MobileJob(_mobile_hash(token))
                _mobile_jobs[job.id] = job
            exe = ensure_pilot()
            try:
                job.proc = subprocess.Popen([str(exe), str(job.folder / "app.ipa")],
                                            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            stderr=subprocess.PIPE, env=_pilot_env(job.folder),
                                            **NO_CONSOLE)
            except Exception as e:
                job.state, job.closed = "setup", True
                remember_error("мобильная раздача: запуск движка", str(e)[:200])
                return self.json({"id": job.id}, 202)
            threading.Thread(target=_mobile_watch, args=(job,), daemon=True).start()
            job.send({"email": email, "password": password, "browse": True})
            creds.clear()
            _mobile_log(f"{job.id[:8]} вход начат")
            return self.json({"id": job.id}, 202)
        if not api:
            return self.status(404)
        job = self.own_job(api[0], token)
        if not job:
            return self.status(404)
        if len(api) == 1 and method == "GET":
            return self.json(_mobile_job_view(job, self.base))
        if len(api) == 1 and method == "DELETE":
            with _mobile_lock:
                _mobile_jobs.pop(job.id, None)
            with job.lock:
                job.state = "cancelled"
            job.dispose()
            _mobile_log(f"{job.id[:8]} клиент вышел")
            return self.status(204)
        if api[1:] == ["code"] and method == "POST":
            code = (_mobile_open(self.body(), token, "/" + job.id + "/code") or {}).get("code")
            if not isinstance(code, str) or not re.fullmatch(r"\d{6}", code):
                return self.status(400)
            with job.lock:
                if job.state != "code" or job.closed:
                    return self.status(409)
                job.state, job.stage, job.phase_started = "starting", "", time.monotonic()
            job.send({"code": code})
            return self.status(204)
        if api[1:] == ["select"] and method == "POST":
            body = self.body() or {}
            app = next((a for a in _mobile_catalog() if a["id"] == body.get("appId")), None)
            if not app:
                return self.status(400)
            with job.lock:
                if job.state != "browse" or job.closed or not job.pilot_waiting:
                    return self.status(409)
                job.selected, job.state, job.notice = app, "catalog", ""
                job.pilot_waiting = False
                job.phase_started = time.monotonic()
            job.send({"app": {"trackId": app["id"], "bundleId": app["bundle"], "trackName": app["name"]}})
            _mobile_log(f"{job.id[:8]} выбрано «{app['name']}» ({app['id']})")
            return self.status(204)
        if api[1:] == ["more"] and method == "POST":
            with job.lock:
                if job.state != "ready" or not job.pilot_waiting:
                    return self.status(409)
                job.state, job.notice = "browse", ""
            return self.status(204)
        return self.status(404)


MOBILE_PAGE = r"""<!doctype html>
<html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="referrer" content="no-referrer">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self'; connect-src 'self'; form-action 'none'; base-uri 'none'">
<title>SideKit — восстановление приложений</title>
<link rel="stylesheet" href="./app.css"><script src="./app.js" defer></script>
</head><body><main>
<h1>Восстановление приложений</h1>
<p id="lead">Приложения, которые вы раньше скачивали, но их убрали из App Store (банки и другие).</p>
<form id="login" autocomplete="off" hidden>
  <p id="privacy">Пароль и код шифруются на этом iPhone и не сохраняются.</p>
  <label>Apple ID (почта или телефон)<input name="email" type="text" autocapitalize="none" spellcheck="false" maxlength="254" required></label>
  <label>Пароль Apple ID<input name="password" type="password" maxlength="1024" required></label>
  <button>Войти</button>
</form>
<form id="challenge" hidden>
  <label>Код подтверждения Apple<input name="code" inputmode="numeric" autocomplete="one-time-code" pattern="[0-9]{6}" maxlength="6" required></label>
  <button>Подтвердить</button>
</form>
<section id="search" hidden>
  <label>Какое приложение вернуть?<input id="query" type="search" placeholder="Например, Сбер" maxlength="100"></label>
  <p id="search-state" role="status"></p>
  <ul id="results"></ul>
</section>
<p id="chosen" hidden></p>
<p id="status" role="status">Открываем…</p>
<div id="progress" hidden><div id="bar"></div></div>
<p id="connection" role="status" hidden></p>
<button id="retry" type="button" hidden>Проверить сейчас</button>
<ul id="packages"></ul>
<p id="delivery"></p>
<button id="more" type="button" hidden>Вернуть ещё одно приложение</button>
<button id="cancel" type="button" hidden>Выйти</button>
<!-- sidekit-mobile -->
</main></body></html>
"""

MOBILE_CSS = r""":root{color-scheme:light dark;font:16px/1.5 -apple-system,system-ui,sans-serif;--surface:#fff;--ink:#17213a;--muted:#51607b;--line:#c9d4e5;--accent:#145acb;--ok:#1d8a4e}
@media (prefers-color-scheme:dark){:root{--surface:#172035;--ink:#f0f3f8;--muted:#c1cce0;--line:#526484;--accent:#2874e7;--ok:#37b36d}}
body{margin:0;background:var(--surface);color:var(--ink)}
main{width:min(100% - 2rem,32rem);margin:clamp(1.2rem,6vw,3rem) auto}
h1{margin:0 0 .5rem;font-size:clamp(1.6rem,6vw,2.3rem);line-height:1.15}
p{margin:.7rem 0;overflow-wrap:anywhere}#lead,#privacy,#search-state,#delivery{color:var(--muted)}
form{margin-top:1.2rem;display:grid;gap:.9rem}
label{display:grid;gap:.35rem;font-weight:600}
input,button,.install{box-sizing:border-box;border-radius:.7rem;font:inherit}
input{width:100%;padding:.7rem;background:var(--surface);color:var(--ink);border:1px solid var(--line)}
button,.install{display:block;width:100%;padding:.75rem 1rem;min-height:48px;color:#fff;background:var(--accent);border:1px solid transparent;cursor:pointer;font-weight:600;text-decoration:none;text-align:center;margin:.6rem 0}
#cancel,#retry{background:var(--surface);color:var(--ink);border-color:var(--line)}
.install.done{background:var(--ok)}
ul{list-style:none;padding:0;margin:.4rem 0}
#results button{display:flex;gap:.75rem;align-items:center;text-align:left;margin:.45rem 0}
#results img{width:40px;height:40px;object-fit:contain;border-radius:.55rem;flex:none}
#packages small{display:block;font-weight:400;opacity:.85;font-size:.85rem}
#chosen{font-weight:650}
#progress{height:6px;border-radius:3px;background:var(--line);overflow:hidden}
#bar{height:100%;width:30%;background:var(--accent);animation:slide 1.4s ease-in-out infinite}
@keyframes slide{0%{margin-left:-30%}100%{margin-left:100%}}
[hidden]{display:none!important}
"""

MOBILE_JS = r"""'use strict';
const $ = s => document.querySelector(s);
const login = $('#login'), challenge = $('#challenge'), search = $('#search'), query = $('#query');
const results = $('#results'), searchState = $('#search-state'), chosen = $('#chosen');
const status = $('#status'), progress = $('#progress'), connection = $('#connection'), retry = $('#retry');
const packages = $('#packages'), delivery = $('#delivery'), more = $('#more'), cancel = $('#cancel');
const api = './api';
const enc = new TextEncoder();
const stages = {
  'machine-identity': 'Готовим вход…', 'authentication-bag': 'Связываемся с Apple…',
  'machine-proof': 'Готовим проверку устройства…', 'account-authentication': 'Apple проверяет вход…',
  'store-provisioning-key': 'Подключаемся к App Store…', 'store-provisioning-request': 'Apple подтверждает устройство…',
  'store-provisioning-proof': 'Завершаем подключение…',
};
const texts = {
  starting: 'Входим в Apple ID…', code: 'Apple прислала код подтверждения на ваши устройства. Введите его.',
  browse: '', catalog: 'Проверяем приложение в App Store…',
  download: 'Проверяем покупку и скачиваем приложение с Apple…', transfer: 'Покупка подтверждена, скачиваем…',
  ready: '', listed: 'Это приложение есть в App Store — установите его оттуда.',
  'catalog-error': 'Не удалось проверить приложение в App Store, попробуйте ещё раз.',
  license: 'Этот Apple ID не скачивал это приложение раньше — вернуть его нельзя.',
  package: 'Apple не выдала файл этого приложения. Попробуйте ещё раз.',
  input: 'Проверьте Apple ID и пароль.', login: 'Apple не приняла вход. Проверьте пароль или код и войдите снова.',
  setup: 'Не получилось, попробуйте войти ещё раз.', timeout: 'Слишком долго ждали — войдите снова.',
  ended: 'Сессия завершена — войдите снова.', cancelled: '',
};
const waiting = ['starting', 'catalog', 'download', 'transfer'];
const alive = ['starting', 'code', 'browse', 'catalog', 'download', 'transfer', 'ready'];
const invite = new URLSearchParams(location.hash.slice(1)).get('share');
let token = sessionStorage.getItem('sk-token'), job = sessionStorage.getItem('sk-job');
let macKey, timer, fails = 0, seq = 0, busy = false, pressedAt = 0, lastCount = 0;

async function call(path, method = 'GET', body) {
  const ctl = new AbortController(), t = setTimeout(() => ctl.abort(), 12000);
  try {
    const r = await fetch(api + path, { method, cache: 'no-store', credentials: 'omit', redirect: 'error', signal: ctl.signal,
      headers: { 'X-Access-Token': token || '', 'Content-Type': 'application/json' }, body: body && JSON.stringify(body) });
    if (!r.ok) throw new Error(String(r.status));
    return r.status === 204 ? undefined : await r.json();
  } catch (e) {
    if (ctl.signal.aborted) throw new Error('timeout');
    if (e instanceof TypeError) throw new Error('network');
    throw e;
  } finally { clearTimeout(t); }
}

async function key() {
  if (macKey !== undefined) return macKey;
  try {
    const { publicKey } = await call('/credentials');
    const raw = Uint8Array.from(atob(publicKey), c => c.charCodeAt(0));
    macKey = await crypto.subtle.importKey('spki', raw, { name: 'RSA-OAEP', hash: 'SHA-256' }, false, ['wrapKey']);
  } catch (e) {
    if (e.message !== '404') throw e;
    macKey = null;
  }
  return macKey;
}

async function secret(path, values) {
  const k = await key();
  if (!k) return call(path, 'POST', values);
  const aes = await crypto.subtle.generateKey({ name: 'AES-GCM', length: 128 }, true, ['encrypt']);
  const iv = crypto.getRandomValues(new Uint8Array(12));
  const [w, c] = await Promise.all([crypto.subtle.wrapKey('raw', aes, k, 'RSA-OAEP'),
    crypto.subtle.encrypt({ name: 'AES-GCM', iv, additionalData: enc.encode(token + '\n' + path) }, aes, enc.encode(JSON.stringify(values)))]);
  const b64 = d => btoa(String.fromCharCode(...new Uint8Array(d)));
  return call(path, 'POST', { wrappedKey: b64(w), nonce: b64(iv), ciphertext: b64(c) });
}

function net(e) {
  const m = e && e.message;
  connection.textContent = navigator.onLine === false ? 'Нет интернета на iPhone. Продолжим, когда он появится.'
    : /^\d{3}$/.test(m || '') ? `SideKit ответил ошибкой ${m}. Пробуем ещё раз…` : 'Нет связи с SideKit. Пробуем ещё раз…';
  connection.hidden = retry.hidden = false;
}
function netOk() { fails = 0; connection.hidden = retry.hidden = true; }
function backoff() { return Math.min(15000, 1000 * 2 ** Math.min(fails++, 4)); }
function poll(delay) { clearTimeout(timer); timer = setTimeout(refresh, delay); }

function hideAll() {
  login.hidden = challenge.hidden = search.hidden = chosen.hidden = more.hidden = cancel.hidden = progress.hidden = true;
}

function showLogin(msg = '') {
  job = null; sessionStorage.removeItem('sk-job'); clearTimeout(timer);
  hideAll(); packages.replaceChildren(); delivery.textContent = ''; lastCount = 0;
  login.hidden = false; status.textContent = msg;
}

function closed() {
  token = job = null; sessionStorage.clear(); clearTimeout(timer); hideAll();
  packages.replaceChildren(); delivery.textContent = '';
  status.textContent = 'Раздача выключена или ссылка больше не действует. Попросите новую ссылку.';
}

function renderPackages(list) {
  if (list.length !== lastCount) {
    packages.replaceChildren(...list.map((p, i) => {
      const li = document.createElement('li'), a = document.createElement('a');
      a.className = 'install'; a.href = p.install; a.dataset.i = i;
      a.append(document.createTextNode('Установить «' + p.name + '»'));
      const s = document.createElement('small'); s.textContent = Math.round(p.size / 1e6) + ' МБ'; a.append(s);
      a.addEventListener('click', () => { pressedAt = Date.now(); delivery.textContent = 'Подтвердите установку в окне iOS.'; poll(1000); });
      li.append(a); return li;
    }));
    lastCount = list.length;
  }
  const last = list[list.length - 1];
  if (!last) { delivery.textContent = ''; return; }
  list.forEach((p, i) => { const a = packages.children[i]?.firstChild; if (a) a.classList.toggle('done', p.served >= p.size); });
  const mb = n => Math.round(n / 1e6);
  delivery.textContent = last.served >= last.size ? 'Файл передан. Приложение появится на экране «Домой» — дождитесь окончания загрузки значка.'
    : last.served > 0 ? `Передаём: ${mb(last.served)} из ${mb(last.size)} МБ…`
    : last.manifest ? 'iPhone принял ссылку, ждём начала загрузки…'
    : pressedAt && Date.now() - pressedAt > 12000 ? 'Если окно iOS не появилось — нажмите «Установить» ещё раз.'
    : pressedAt ? 'Подтвердите установку в окне iOS.' : 'Готово. Нажмите «Установить», затем подтвердите в окне iOS.';
}

async function refresh() {
  if (!job || busy) return;
  let r;
  try { r = await call('/' + job); }
  catch (e) {
    if (e.message === '401') return closed();
    if (e.message === '404') return showLogin(lastCount ? 'Время ссылки на файл истекло. Войдите снова.' : 'Сессия истекла. Войдите снова.');
    net(e); return poll(backoff());
  }
  netOk();
  if (!alive.includes(r.state)) return showLogin(texts[r.state] ?? 'Не получилось. Войдите снова.');
  hideAll(); cancel.hidden = false;
  challenge.hidden = r.state !== 'code';
  progress.hidden = !waiting.includes(r.state);
  status.textContent = (r.state === 'starting' && stages[r.stage]) || texts[r.state] || '';
  if (r.state === 'browse') {
    search.hidden = false;
    status.textContent = texts[r.notice] || (r.packages.length ? '' : 'Вход выполнен.');
    if (!query.value) query.focus();
  } else if (waiting.includes(r.state) && chosen.textContent) chosen.hidden = false;
  renderPackages(r.packages || []);
  more.hidden = !(r.state === 'ready' && r.more);
  poll(r.state === 'starting' ? 800 : r.state === 'browse' || r.state === 'code' ? 4000 : 1500);
}

async function find(n) {
  const q = query.value.trim();
  if (q.length < 2) { results.replaceChildren(); searchState.textContent = ''; return; }
  try {
    const list = await call('/search?q=' + encodeURIComponent(q));
    if (n !== seq) return;
    searchState.textContent = list.length ? '' : 'Не нашли в базе SideKit. Попробуйте другое название.';
    results.replaceChildren(...list.map(app => {
      const li = document.createElement('li'), b = document.createElement('button');
      b.type = 'button';
      if (app.icon) { const img = document.createElement('img'); img.src = api + '/icon/' + app.id; img.alt = ''; img.loading = 'lazy'; b.append(img); }
      b.append(document.createTextNode(app.name));
      b.addEventListener('click', () => pick(app));
      li.append(b); return li;
    }));
  } catch (e) { if (e.message === '401') closed(); else searchState.textContent = 'Нет связи, повторите поиск.'; }
}
query.addEventListener('input', () => { const n = ++seq; clearTimeout(query.t); query.t = setTimeout(() => find(n), 180); });

async function pick(app) {
  if (busy) return;
  busy = true; clearTimeout(timer);
  search.hidden = true; chosen.textContent = app.name; chosen.hidden = false; progress.hidden = false;
  status.textContent = texts.catalog; pressedAt = 0;
  try { await call('/' + job + '/select', 'POST', { appId: app.id }); }
  catch (e) { if (e.message === '401') { busy = false; return closed(); } }
  busy = false; query.value = ''; results.replaceChildren(); refresh();
}

more.addEventListener('click', async () => {
  try { await call('/' + job + '/more', 'POST'); } catch (e) { if (e.message === '401') return closed(); }
  chosen.textContent = ''; refresh();
});

login.addEventListener('submit', async ev => {
  ev.preventDefault();
  const values = Object.fromEntries(new FormData(login));
  hideAll(); progress.hidden = false; status.textContent = texts.starting;
  try {
    const r = await secret('/start', values);
    login.reset(); job = r.id; sessionStorage.setItem('sk-job', job); refresh();
  } catch (e) {
    if (e.message === '401') return closed();
    showLogin(e.message === '409' ? 'Сейчас входят другие клиенты. Подождите минуту и попробуйте снова.'
      : e.message === '503' ? 'SideKit ещё готовится. Попробуйте через минуту.'
      : e.message === '400' ? texts.input : 'Не удалось начать вход. Проверьте интернет и попробуйте снова.');
  }
});

challenge.addEventListener('submit', async ev => {
  ev.preventDefault();
  if (busy) return;
  busy = true; clearTimeout(timer);
  const values = Object.fromEntries(new FormData(challenge));
  challenge.reset(); challenge.hidden = true; progress.hidden = false; status.textContent = texts.starting;
  try { await secret('/' + job + '/code', values); }
  catch (e) { if (e.message === '401') { busy = false; return closed(); } if (e.message === '400') status.textContent = 'Код — это 6 цифр.'; }
  busy = false; refresh();
});

cancel.addEventListener('click', async () => {
  if (job) { try { await call('/' + job, 'DELETE'); } catch {} }
  query.value = ''; chosen.textContent = ''; showLogin('Вы вышли. Пароль и код не сохранялись.');
});

retry.addEventListener('click', () => { job ? refresh() : open(); });
async function open() {
  try {
    if (invite) {
      if (!/^[a-f0-9]{64}$/.test(invite)) return closed();
      if (sessionStorage.getItem('sk-invite') !== invite || !token) {
        token = (await call('/activate', 'POST', { invite })).token;
        sessionStorage.setItem('sk-token', token); sessionStorage.setItem('sk-invite', invite); sessionStorage.removeItem('sk-job'); job = null;
      }
      history.replaceState(null, '', location.pathname);
    }
    if (!token) return closed();
    await call('/access');
    key().catch(() => {});
    netOk();
    if (job) { status.textContent = 'Восстанавливаем…'; refresh(); } else showLogin();
  } catch (e) {
    if (e.message === '401') return closed();
    net(e); setTimeout(open, backoff());
  }
}
document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'visible' && job) poll(0); });
window.addEventListener('online', () => job ? poll(0) : open());
open();
"""



def _open_tunnel(remote_port: int):
    return subprocess.Popen(
        _share_ssh_base()[:1] + ["-N", "-o", "ExitOnForwardFailure=yes",
                                 "-o", "ServerAliveInterval=30", "-o", "ServerAliveCountMax=3",
                                 "-R", f"127.0.0.1:{remote_port}:127.0.0.1:{SHARE_PORT}"]
        + _share_ssh_base()[1:],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
        text=True, **NO_CONSOLE)


def _tunnel_err(t) -> str:
    try:
        return (t.stderr.read() or "").strip()[-300:]
    except Exception:
        return ""


def _start_tunnel(previous: str = "") -> tuple:
    """Поднимает туннель; возвращает (процесс, публичный адрес, ошибка).
    Сначала пробует прежний слот, чтобы выданные ссылки продолжали работать."""
    if _share_mode == "root":
        # Старый туннель, оборванный без выхода (перезапуск SideKit), может
        # держать порт на сервере — тогда новый не встанет. Снимаем только
        # слушающий sshd на этом порту, к Caddy и роботам это не относится.
        try:
            subprocess.run(_share_ssh_base() + [
                f"pid=$(ss -ltnpH 'sport = :{SHARE_ROOT_PORT}' | grep -o 'pid=[0-9]*' "
                "| head -1 | cut -d= -f2); [ -n \"$pid\" ] && "
                "case \"$(ps -o comm= -p $pid)\" in sshd*) kill $pid;; esac; true"],
                capture_output=True, timeout=20, **NO_CONSOLE)
        except Exception:
            pass
        if not IS_WINDOWS:
            # Хвост прошлого запуска SideKit на этом Маке (родитель умер, а
            # ssh живёт) держит порт: снимаем его — наш туннель сейчас не жив.
            subprocess.run(["pkill", "-f", f"-R 127.0.0.1:{SHARE_ROOT_PORT}:127.0.0.1:{SHARE_PORT}"],
                           capture_output=True, timeout=10)
        t = _open_tunnel(SHARE_ROOT_PORT)
        for _ in range(8):                   # сразу вышел = порт не отдали
            if t.poll() is not None:
                return None, "", _tunnel_err(t) or "туннель не поднялся"
            time.sleep(0.5)
        return t, f"https://{SHARE_HOST}/mac", ""
    # Ключ ipashare: занимаем первый свободный слот. Если слот занят (другая
    # машина раздаёт или висит старый туннель), ssh сразу выходит — берём
    # следующий. Так несколько машин раздают одновременно без настроек.
    err = ""
    slots = list(SHARE_SLOTS)
    m = re.search(r"/p(\d+)$", previous or "")
    if m and int(m.group(1)) in slots:
        slots.remove(int(m.group(1)))
        slots.insert(0, int(m.group(1)))
    for port in slots:
        t = _open_tunnel(port)
        for _ in range(8):
            if t.poll() is not None:
                break
            time.sleep(0.5)
        if t.poll() is None:
            return t, f"https://{SHARE_HOST}/p{port}", ""
        err = _tunnel_err(t)
        if "forwarding failed" not in err:
            break                        # не занятость слота, а настоящая ошибка
    return None, "", err


def share_start(folder: str, files: list) -> dict:
    """Включает раздачу выбранных .ipa одной ссылкой и проверяет всю цепочку
    снаружи (сервер → туннель → эта машина), прежде чем отдать ссылку."""
    if not share_available():
        return {"ok": False, "error": "У этого компьютера нет доступа к раздаче по ссылке."}
    if folder not in {f["path"] for f in share_folders()}:
        return {"ok": False, "error": "Нет такой папки"}
    items = []
    for name in files or []:
        p = Path(folder) / Path(str(name)).name      # только имя: из папки не выйти
        if p.suffix.lower() == ".ipa" and p.is_file():
            items.append(dict(_share_ipa_meta(p), path=str(p)))
    if not items:
        return {"ok": False, "error": "Не выбрано ни одного приложения"}
    import secrets
    ok, prefix, err = _ensure_share_transport()
    if not ok:
        return {"ok": False, "error": "Не удалось включить раздачу: " + err}
    with _share_lock:
        _share.update(token=secrets.token_urlsafe(9), items=items, folder=folder,
                      started=time.time(), prefix=prefix)
        token = _share["token"]
    err = ""
    for _ in range(15):
        if _share_tunnel is None or _share_tunnel.poll() is not None:
            err = _tunnel_err(_share_tunnel) if _share_tunnel else err
            break
        try:
            if _fetch(f"{prefix}/{token}/", timeout=6):
                return share_status()
        except Exception as e:
            err = str(e)[:200]
        time.sleep(1)
    share_stop()
    remember_error("раздача по ссылке", err or "туннель не поднялся")
    return {"ok": False, "error": "Не удалось включить раздачу: " + (err or "сервер не ответил")}


import atexit as _atexit
_atexit.register(mobile_share_stop)
_atexit.register(share_stop)        # закрыли SideKit — туннель не остаётся висеть


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass  # keep quiet, there's no visible terminal anyway

    def _send_json(self, obj, status=200):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _send_html(self, html: str):
        body = html.encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _read_json_body(self) -> dict:
        length = int(self.headers.get("Content-Length", 0))
        if length == 0:
            return {}
        raw = self.rfile.read(length)
        try:
            return json.loads(raw)
        except Exception:
            return {}

    def do_GET(self):
        self._timed(self._do_GET)

    def do_POST(self):
        self._timed(self._do_POST)

    def _timed(self, fn) -> None:
        """Медленные запросы окна пишем в slow.log — по нему видно, что
        именно висело, если окно опять застрянет на «загружаю»."""
        started = time.time()
        try:
            fn()
        finally:
            took = time.time() - started
            if took > 20:
                try:
                    log = LOCK_DIR / "slow.log"
                    if log.exists() and log.stat().st_size > 256 * 1024:
                        log.unlink()
                    with open(log, "a", encoding="utf-8") as f:
                        f.write("%s %5.0f с %s %s\n" % (time.strftime("%d.%m %H:%M:%S"), took,
                                                        self.command, self.path.split("?")[0]))
                except Exception:
                    pass

    def _do_GET(self):
        try:
            path = self.path.split("?")[0]
            query = {}
            if "?" in self.path:
                from urllib.parse import parse_qs
                query = {k: v[0] for k, v in parse_qs(self.path.split("?", 1)[1]).items()}

            if path == "/":
                self._send_html(active_index_html().read_text(encoding="utf-8"))
            elif path == "/favicon.ico":
                # Окно на Windows рисует Edge, и без своей иконки он ставит
                # свою. Отдаём иконку приложения - она попадает и в заголовок
                # окна, и в панель задач.
                icon = RESOURCES_DIR / "SideKit.ico"
                if icon.exists():
                    body = icon.read_bytes()
                    self.send_response(200)
                    self.send_header("Content-Type", "image/x-icon")
                    self.send_header("Content-Length", str(len(body)))
                    self.send_header("Cache-Control", "max-age=86400")
                    self.end_headers()
                    self.wfile.write(body)
                else:
                    self.send_response(204)
                    self.end_headers()
            elif path == "/api/device-info":
                self._send_json(device_info(query.get("udid")))
            elif path == "/api/diagnose-progress":
                self._send_json(dict(_diagnose_job))
            elif path == "/api/report-progress":
                self._send_json(report_state())
            elif path == "/api/setup-progress":
                from urllib.parse import parse_qs, urlparse
                step = (parse_qs(urlparse(self.path).query).get("step") or [""])[0]
                self._send_json(setup_step_state(step))
            elif path == "/api/status":
                status = get_status()
                status["version"] = SERVER_VERSION
                status["update"] = update_note()
                status["share"] = {"available": share_available(),
                                   "can_request": share_can_request()}
                status["access"] = {"allowed": access_allowed(),
                                    "reason": _access.get("reason", "")}
                self._send_json(status)
            elif path == "/api/mobile-share/status":
                self._send_json(mobile_share_status())
            elif path == "/api/share-status":
                self._send_json(share_status())
            elif path == "/api/share-folders":
                self._send_json({"ok": True, "folders": share_folders()})
            elif path == "/api/share-list":
                self._send_json(share_list(query.get("folder", "")))
            elif path == "/api/devices":
                devices = list_devices()
                for found in (devices.get("devices") or []):
                    if not found.get("over_wifi") and not found.get("needs_trust"):
                        threading.Thread(target=auto_enable_wifi,
                                         args=(found.get("udid", ""),), daemon=True).start()
                # The moment a phone is seen, write down what's on it. Waiting
                # for the user to open a particular screen would mean losing
                # the ids of apps that vanish before they ever do.
                for device in devices.get("devices", []):
                    if not device.get("needs_trust"):
                        remember_installed_apps(None, device.get("udid"))
                        break
                self._send_json(devices)
            elif path == "/api/apps":
                result = list_apps(query.get("udid"), query.get("system") == "1")
                # Start pulling icons for exactly the apps about to be shown,
                # so they're already on their way by the time the page asks.
                if result.get("apps"):
                    bundle_ids = [a["bundle_id"] for a in result["apps"]]
                    prefetch_icons(bundle_ids, query.get("udid"))
                    # Record their App Store ids while the apps are still
                    # here to be asked - that record is the only way back if
                    # one of them disappears later.
                    remember_installed_apps(bundle_ids, query.get("udid"))
                self._send_json(result)
            elif path == "/api/configurator":
                self._send_json({
                    "present": configurator_present(),
                    "catches": configurator_catches(),
                    "purchases_count": len(configurator_purchases()),
                })
            elif path == "/api/configurator-purchases":
                self._send_json({"apps": configurator_purchases()})
            elif path == "/api/relay-list":
                self._send_json({"machine": machine_id(), "items": relay_list()})
            elif path == "/api/vanished-apps":
                remember_installed_apps(None, query.get("udid"))
                result = list_vanished_apps(query.get("udid"), query.get("all") == "1")
                # Приложений с других телефонов на устройстве нет, значков
                # тоже - тянем их из App Store пачкой, пока человек смотрит.
                need_icons = [a.get("bundle_id") for a in result.get("apps", [])
                              if a.get("bundle_id")]
                if need_icons:
                    def icons_job():
                        resolve_missing_store_ids(need_icons)
                        fetch_store_icons(need_icons)
                        repair_store_icons()

                    threading.Thread(target=icons_job, daemon=True).start()
                # The phone still holds the home-screen icon of a vanished
                # app, so this list can look like the home screen too - but
                # nothing has asked for those icons before now.
                if result.get("apps"):
                    prefetch_icons([a["bundle_id"] for a in result["apps"]], query.get("udid"))
                self._send_json(result)
            elif path == "/api/restore-progress":
                self._send_json(get_restore_progress())
            elif path == "/api/app-icon":
                bundle_id = query.get("bundle_id", "")
                icon = read_cached_icon(bundle_id, wait_seconds=3.0)
                # Нет значка или серая заглушка — App Store спросит фоновый
                # работник; запрос окна не ждёт сеть ни секунды.
                provisional = icon is None or (len(icon) < PLACEHOLDER_ICON_LIMIT
                                               and bundle_id not in _store_icon_marks())
                if provisional:
                    _queue_store_icon(bundle_id)
                if icon is None:
                    self._send_json({"error": "no icon"}, status=404)
                else:
                    self.send_response(200)
                    self.send_header("Content-Type", icon_content_type(icon))
                    self.send_header("Content-Length", str(len(icon)))
                    self.send_header("Cache-Control", "no-store" if provisional else "max-age=86400")
                    self.end_headers()
                    self.wfile.write(icon)
            elif path == "/api/memory-stats":
                known = load_known_apps()
                self._send_json({
                    "count": len([1 for v in known.values() if v.get("item_id")]),
                    "collecting": _remember_running,
                })
            elif path == "/api/downloads":
                self._send_json({"files": list_downloaded_ipas()})
            elif path == "/api/apple-id-status":
                self._send_json(ipatool_auth_status())
            elif path == "/api/search":
                term = query.get("q", "")
                limit = int(query.get("limit", "8"))
                self._send_json(ipatool_search(term, limit))
            elif path == "/api/download-progress":
                self._send_json(get_download_progress())
            elif path == "/api/install-progress":
                self._send_json(get_install_progress())
            elif path == "/api/login-progress":
                self._send_json(login_progress())
            else:
                self._send_json({"error": "not found"}, status=404)
        except ConnectionError:
            # Окно закрыли или перезагрузили, пока сервер дописывал ответ (частый
            # случай на /api/devices при сканировании). Это обрыв со стороны
            # клиента, а не сбой — не пишем в отчёт и не шлём 500 в мёртвый сокет.
            pass
        except Exception as e:
            # Такая ошибка обязана попадать в отчёт: иначе «ошибка 500» так и
            # остаётся загадкой, а причина есть прямо здесь.
            remember_error(self.path.split("?")[0], traceback.format_exc())
            self._send_json({"error": str(e), "trace": traceback.format_exc()}, status=500)

    def _do_POST(self):
        try:
            path = self.path.split("?")[0]
            body = self._read_json_body()

            if path in _GUARDED_PATHS and not access_allowed():
                return self._send_json(access_block_payload())

            if path == "/api/setup":
                self._send_json(run_setup())
            elif path.startswith("/api/setup/"):
                self._send_json(start_setup_step(path.rsplit("/", 1)[-1]))
            elif path == "/api/logout":
                self._send_json(ipatool_logout())
            elif path == "/api/login":
                self._send_json(start_login(body.get("email", ""), body.get("password", ""),
                                            body.get("auth_code"), bool(body.get("force"))))
            elif path == "/api/download":
                dest = body.get("dest_path")
                want_desktop = False
                if not dest and body.get("to_desktop"):
                    # Выгрузка «на Рабочий стол». Качаем ВСЕГДА в свою доступную
                    # папку (движок туда точно пишет), а на стол кладём потом
                    # через Finder — у него доступ есть даже без FDA у движка.
                    want_desktop = True
                    EXPORTED_DIR.mkdir(parents=True, exist_ok=True)
                    safe = re.sub(r"[^\w .()\-]+", "_", (body.get("name") or body.get("bundle_id") or "app"))
                    dest = str(EXPORTED_DIR / (safe + ".ipa"))
                self._send_json(ipatool_download(body.get("bundle_id", ""), bool(body.get("purchase")),
                                                 dest, want_desktop))
            elif path == "/api/apply-update":
                self._send_json(apply_update_now())
            elif path == "/api/update-now":
                self._send_json(update_now())
            elif path in ("/api/mobile-share/start", "/api/mobile-share/stop"):
                # Только из окна SideKit: чужая страница в браузере не может
                # прислать сюда JSON без предварительного запроса CORS.
                if self.headers.get_content_type() != "application/json" or \
                        self.headers.get("Origin") not in (None, f"http://127.0.0.1:{self.server.server_port}"):
                    self._send_json({"ok": False, "error": "запрос не из окна SideKit"})
                elif path.endswith("/start"):
                    self._send_json(mobile_share_start())
                else:
                    self._send_json(mobile_share_stop())
            elif path == "/api/share-start":
                self._send_json(share_start(body.get("folder", ""), body.get("files") or []))
            elif path == "/api/share-stop":
                self._send_json(share_stop())
            elif path == "/api/share-request":
                self._send_json(share_request())
            elif path == "/api/report":
                self._send_json(start_report())
            elif path == "/api/sync-db":
                self._send_json(sync_apps_db())
            elif path == "/api/export-db":
                self._send_json(export_apps_db())
            elif path == "/api/enable-wifi":
                self._send_json(enable_wifi_connections(body.get("udid")))
            elif path == "/api/diagnose":
                self._send_json(start_diagnose(body.get("udid")))
            elif path == "/api/pick-ipa-files":
                self._send_json(pick_ipa_files())
            elif path == "/api/pick-save-path":
                self._send_json(pick_save_path_dialog(body.get("default_name", "app.ipa")))
            elif path == "/api/reveal":
                self._send_json(reveal_in_finder(body.get("path", "")))
            elif path == "/api/install":
                self._send_json(install_ipa(body.get("ipa_path", ""), body.get("udid")))
            elif path == "/api/relay-send":
                self._send_json(relay_send(body.get("ipa_path", ""), body.get("name", ""),
                                           body.get("bundle", ""), body.get("target", "all")))
            elif path == "/api/relay-install":
                iid = body.get("id", "")
                p = relay_fetch(iid)
                if not p:
                    self._send_json({"ok": False, "error": "не удалось скачать посылку с сервера"})
                else:
                    res = install_ipa(p, body.get("udid"))
                    # чистим посылку с сервера сразу — файл уже у нас и ставится
                    if res.get("ok") or res.get("running"):
                        relay_done(iid)
                    self._send_json(res)
            elif path == "/api/restore":
                item_id = body.get("item_id")
                try:
                    item_id = int(item_id) if item_id else None
                except (TypeError, ValueError):
                    item_id = None
                self._send_json(restore_app(body.get("bundle_id", ""), item_id,
                                            body.get("name"), body.get("udid")))
            elif path == "/api/download-control":
                action = body.get("action", "")
                if action == "cancel" and get_install_progress().get("running"):
                    # Past the download stage the same button has to stop the
                    # install instead, or "cancel" would quietly do nothing.
                    self._send_json(cancel_install())
                else:
                    self._send_json(control_download(action))
            elif path == "/api/uninstall":
                self._send_json(uninstall_app(body.get("bundle_id", ""), body.get("udid")))
            elif path == "/api/pick-file":
                self._send_json(pick_file_dialog())
            elif path == "/api/shutdown":
                self._send_json({"ok": True})
                threading.Thread(target=_delayed_exit, daemon=True).start()
            elif path == "/api/sign":
                self._send_json(sign_ipa(
                    body.get("ipa_path", ""), body.get("cert_path", ""),
                    body.get("cert_password", ""), body.get("profile_path", ""),
                    body.get("output_path"),
                ))
            else:
                self._send_json({"error": "not found"}, status=404)
        except ConnectionError:
            # Окно закрыли или перезагрузили, пока сервер дописывал ответ (частый
            # случай на /api/devices при сканировании). Это обрыв со стороны
            # клиента, а не сбой — не пишем в отчёт и не шлём 500 в мёртвый сокет.
            pass
        except Exception as e:
            # Такая ошибка обязана попадать в отчёт: иначе «ошибка 500» так и
            # остаётся загадкой, а причина есть прямо здесь.
            remember_error(self.path.split("?")[0], traceback.format_exc())
            self._send_json({"error": str(e), "trace": traceback.format_exc()}, status=500)


def _delayed_exit():
    time.sleep(0.3)
    os._exit(0)


def seed_known_apps() -> None:
    """Merges the bundled known_apps.json into this machine's record. Those
    ids are what let a fresh install already offer to bring apps back -
    including apps Apple has since pulled from the store, whose ids can no
    longer be looked up anywhere.

    Merging rather than copying-if-absent on purpose: the record gets created
    the moment a phone is plugged in, so a copy-only version loses the whole
    bundled list to a race with the first scan. Anything already known about
    an app (its seen_on history in particular) wins over the bundled entry."""
    source = RESOURCES_DIR / "known_apps.json"
    if not source.exists():
        return
    try:
        bundled = json.loads(source.read_text(encoding="utf-8"))
    except Exception:
        return
    if not isinstance(bundled, dict):
        return

    known = load_known_apps()
    added = 0
    for bundle_id, entry in bundled.items():
        if bundle_id not in known:
            known[bundle_id] = entry
            added += 1
        elif not known[bundle_id].get("item_id") and entry.get("item_id"):
            known[bundle_id]["item_id"] = entry["item_id"]
            known[bundle_id].setdefault("name", entry.get("name", ""))
            added += 1
    if added:
        save_known_apps(known)


def open_ui_window(url: str) -> None:
    """Shows the interface. On macOS the native window (SideKitUI) is started
    by the launcher and this is only a fallback; on Windows there is no such
    binary, so Edge is opened in app mode instead - same look as a real
    window, no address bar or tabs, and it is already on every Windows 10/11
    machine."""
    if IS_MAC:
        # На Маке окно рисует SideKitUI. Раньше здесь был откат на браузер:
        # если движок уже работал, интерфейс открывался вкладкой в браузере -
        # именно это и выглядело как «программа стала браузерной».
        ui = RESOURCES_DIR.parent / "MacOS" / "SideKitUI"
        if ui.exists():
            try:
                subprocess.Popen([str(ui), url])
                return
            except Exception:
                pass

    if IS_WINDOWS:
        candidates = [
            Path(os.environ.get("PROGRAMFILES(X86)", r"C:\Program Files (x86)"))
            / "Microsoft" / "Edge" / "Application" / "msedge.exe",
            Path(os.environ.get("PROGRAMFILES", r"C:\Program Files"))
            / "Microsoft" / "Edge" / "Application" / "msedge.exe",
            Path(os.environ.get("LOCALAPPDATA", "")) / "Microsoft" / "Edge"
            / "Application" / "msedge.exe",
            # Если Edge удалён - Chrome умеет то же самое отдельным окном.
            Path(os.environ.get("PROGRAMFILES", r"C:\Program Files"))
            / "Google" / "Chrome" / "Application" / "chrome.exe",
            Path(os.environ.get("PROGRAMFILES(X86)", r"C:\Program Files (x86)"))
            / "Google" / "Chrome" / "Application" / "chrome.exe",
            Path(os.environ.get("LOCALAPPDATA", "")) / "Google" / "Chrome"
            / "Application" / "chrome.exe",
        ]
        for browser in candidates:
            if browser.exists():
                try:
                    subprocess.Popen([
                        str(browser), f"--app={url}",
                        f"--user-data-dir={LOCK_DIR / 'window'}",  # own window, not a tab
                        "--window-size=1100,820",
                    ], **NO_CONSOLE)
                    return
                except Exception:
                    break
    webbrowser.open(url)



# ---------------------------------------------------------------------------
# Обновления по интернету
#
# Программа - это два файла: движок (server.py) и интерфейс (index.html).
# Они лежат в открытом хранилище, и при запуске SideKit смотрит, не появилось
# ли там версии свежее. Скачанное кладётся в папку пользователя (в /Applications
# без пароля администратора не записать) и подхватывается при следующем старте.
UPDATE_BASE = "https://raw.githubusercontent.com/dinarishakov186-source/sidekit/main/"
UPDATE_URL_FILE = LOCK_DIR / "update_url.txt"
UPDATE_DIR = LOCK_DIR / "update"
_update_note: dict = {}


def update_base_url() -> str:
    """Адрес хранилища. Лежит в файле, чтобы можно было поменять без пересборки."""
    try:
        if UPDATE_URL_FILE.exists():
            custom = UPDATE_URL_FILE.read_text(encoding="utf-8").strip()
            if custom.startswith("https://"):
                return custom if custom.endswith("/") else custom + "/"
    except Exception:
        pass
    return UPDATE_BASE


def _https_context():
    """Проверка сертификатов. На Windows у Python бывает пустой список
    доверенных центров - тогда любая загрузка падает с CERTIFICATE_VERIFY_FAILED,
    и обновления молча не приезжают. Набор сертификатов есть в certifi, он
    ставится вместе с библиотекой для iPhone."""
    import ssl
    # Сначала certifi: на Windows системный список бывает и непустым, но без
    # нужных центров - тогда загрузка всё равно падает. Набор certifi полный.
    try:
        import certifi
        return ssl.create_default_context(cafile=certifi.where())
    except Exception:
        pass
    try:
        return ssl.create_default_context()
    except Exception:
        return None


def _fetch(url: str, timeout: int = 20) -> bytes:
    import urllib.request
    request = urllib.request.Request(url, headers={"User-Agent": "SideKit"})
    context = _https_context()
    with urllib.request.urlopen(request, timeout=timeout, context=context) as response:
        return response.read()


def _version_of(path: Path) -> str:
    try:
        text = path.read_text(encoding="utf-8")
        return text.split('SERVER_VERSION = "', 1)[1].split('"', 1)[0]
    except Exception:
        return ""


def running_version() -> str:
    """Версия, которая реально будет работать: своя или уже скачанная."""
    found = _version_of(UPDATE_DIR / "server.py")
    return max(found, SERVER_VERSION) if found else SERVER_VERSION


def heal_installed_copy() -> None:
    """Если мы сами запущены из папки обновлений, а в папке программы лежит
    версия постарше - переписываем её собой. Старая версия сделать этого не
    могла (в ней такого кода нет), поэтому лечит всегда новая: со следующего
    запуска ярлык открывает уже свежий файл напрямую."""
    try:
        running_file = Path(os.path.abspath(__file__))
        if UPDATE_DIR not in running_file.parents:
            return
        installed = RESOURCES_DIR / "server.py"
        if not installed.exists() or not os.access(str(RESOURCES_DIR), os.W_OK):
            return
        if _version_of(installed) >= SERVER_VERSION:
            return
        shutil.copy2(running_file, installed)
        page = running_file.with_name("index.html")
        if page.exists():
            shutil.copy2(page, RESOURCES_DIR / "index.html")
    except Exception:
        pass


BOOT_MARK = LOCK_DIR / "boot_attempt.json"
PREV_DIR = LOCK_DIR / "previous"


def keep_previous_version() -> None:
    """Прячет нынешнюю рабочую версию про запас - на случай, если следующая
    окажется негодной. Обновления доезжают до трёх компьютеров сразу, и
    возможность вернуться назад важнее лишних десяти мегабайт на диске."""
    try:
        PREV_DIR.mkdir(parents=True, exist_ok=True)
        for name in ("server.py", "index.html"):
            source = RESOURCES_DIR / name
            if source.exists():
                shutil.copy2(source, PREV_DIR / name)
    except Exception:
        pass


def note_boot_attempt() -> None:
    """Отмечает, что версия начала запускаться. Метка снимается, когда окно
    уже отвечает; если она осталась - значит прошлый запуск не дожил."""
    try:
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        BOOT_MARK.write_text(json.dumps({"version": SERVER_VERSION, "at": time.time()}),
                             encoding="utf-8")
    except Exception:
        pass


def clear_boot_attempt() -> None:
    try:
        BOOT_MARK.unlink(missing_ok=True)
    except Exception:
        pass


def rollback_if_last_boot_failed() -> None:
    """Если прошлый запуск этой же версии не дошёл до рабочего состояния -
    возвращаем предыдущую. Иначе неудачное обновление превращается в
    программу, которая больше не открывается, и починить её некому."""
    try:
        if not BOOT_MARK.exists():
            return
        mark = json.loads(BOOT_MARK.read_text(encoding="utf-8"))
        if mark.get("version") != SERVER_VERSION:
            clear_boot_attempt()
            return
        previous = PREV_DIR / "server.py"
        if not previous.exists() or _version_of(previous) >= SERVER_VERSION:
            clear_boot_attempt()
            return
        remember_error("откат", "версия " + SERVER_VERSION + " не запустилась, "
                       "возвращаю " + _version_of(previous))
        target = RESOURCES_DIR if os.access(str(RESOURCES_DIR), os.W_OK) else UPDATE_DIR
        target.mkdir(parents=True, exist_ok=True)
        shutil.copy2(previous, target / "server.py")
        page = PREV_DIR / "index.html"
        if page.exists():
            shutil.copy2(page, target / "index.html")
        clear_boot_attempt()
        os.environ["SIDEKIT_ROLLED_BACK"] = "1"
        os.execv(GUI_PYTHON_EXE, [GUI_PYTHON_EXE, str(target / "server.py")] + sys.argv[1:])
    except Exception:
        clear_boot_attempt()


def adopt_update_if_ready() -> None:
    """Если рядом лежит скачанная версия свежее нынешней - запускаемся из неё.
    Она уже прошла проверку запуском при скачивании."""
    if os.environ.get("SIDEKIT_UPDATED") == "1":
        return                      # уже работаем из обновления
    candidate = UPDATE_DIR / "server.py"
    if not candidate.exists() or _version_of(candidate) <= SERVER_VERSION:
        return
    # Если папку программы можно переписать (на Windows она в профиле
    # пользователя), вселяем обновление прямо в неё. Тогда в следующий раз
    # ярлык сразу запустит новую версию, без промежуточного перезапуска -
    # а он и приводил к тому, что программа оказывалась под консольным
    # python.exe вместо безоконного.
    installed = RESOURCES_DIR / "server.py"
    try:
        if os.access(RESOURCES_DIR, os.W_OK) and installed.exists():
            shutil.copy2(candidate, installed)
            updated_page = UPDATE_DIR / "index.html"
            if updated_page.exists():
                shutil.copy2(updated_page, RESOURCES_DIR / "index.html")
            shutil.rmtree(UPDATE_DIR, ignore_errors=True)
            os.environ["SIDEKIT_UPDATED"] = "1"
            os.environ["SIDEKIT_HOME"] = str(RESOURCES_DIR)
            os.execv(GUI_PYTHON_EXE, [GUI_PYTHON_EXE, str(installed)] + sys.argv[1:])
    except Exception:
        pass                        # не вышло - едем прежним путём

    keep_previous_version()
    os.environ["SIDEKIT_UPDATED"] = "1"
    os.environ["SIDEKIT_HOME"] = str(RESOURCES_DIR)
    try:
        os.execv(GUI_PYTHON_EXE, [GUI_PYTHON_EXE, str(candidate)] + sys.argv[1:])
    except Exception:
        pass                        # не вышло - работаем как есть


# Общая база на своём сервере: программы сами отправляют туда найденные номера
# приложений и забирают чужие. Ключ лежит здесь же - он защищает не тайну (в
# базе только общедоступные номера из App Store), а от случайного мусора извне.
DB_SYNC_URL = "http://95.105.28.35:8900/db"
DB_SYNC_TOKEN = "7_aR8EoQKVYR-Ok6QpS_QVAvPk5zz5iTrJA9hhPEQFg"
DB_SYNC_FILE = LOCK_DIR / "db_sync.json"


def db_sync_settings() -> tuple:
    """Адрес и ключ. Лежат в файле, если нужно поменять без пересборки."""
    url, token = DB_SYNC_URL, DB_SYNC_TOKEN
    try:
        if DB_SYNC_FILE.exists():
            saved = json.loads(DB_SYNC_FILE.read_text(encoding="utf-8"))
            url = saved.get("url") or url
            token = saved.get("token") or token
    except Exception:
        pass
    return url, token


def sync_apps_db() -> dict:
    """Отправляет свою базу на общий сервер и забирает общую. Обмен в одну
    ходку: сервер сливает присланное со своим и сразу возвращает итог."""
    if _download_state.get("running") or _install_state.get("running") or _login_running:
        return {"ok": False, "skipped": True}
    url, token = db_sync_settings()
    if not url or not token:
        return {"ok": False, "error": "не настроено"}
    mine = load_known_apps() or {}
    try:
        import urllib.request
        request = urllib.request.Request(
            url, data=json.dumps({"apps": mine}, ensure_ascii=False).encode("utf-8"),
            headers={"Content-Type": "application/json", "X-Token": token,
                     "User-Agent": "SideKit"}, method="POST")
        with urllib.request.urlopen(request, timeout=60, context=_https_context()) as answer:
            reply = json.loads(answer.read().decode("utf-8", "replace"))
    except Exception as e:
        remember_error("общая база", str(e)[:200])
        return {"ok": False, "error": str(e)[:200]}

    theirs = reply.get("apps") if isinstance(reply, dict) else None
    added = 0
    if isinstance(theirs, dict):
        for bundle_id, entry in theirs.items():
            if not isinstance(entry, dict):
                continue
            ours = mine.get(bundle_id)
            if not isinstance(ours, dict):
                mine[bundle_id] = dict(entry)
                added += 1
                continue
            if not ours.get("item_id") and entry.get("item_id"):
                ours["item_id"] = entry["item_id"]
                ours.pop("no_store_id", None)
                added += 1
            if (not ours.get("name") or ours.get("name") == bundle_id) and entry.get("name"):
                ours["name"] = entry["name"]
        if added:
            save_known_apps(mine)
    return {"ok": True, "отправлено": len(mine), "принято новых": added,
            "всего на сервере": reply.get("count")}


def merge_shared_apps_db() -> int:
    """Забирает общую базу App Store ID из того же хранилища и подмешивает к
    своей. Смысл простой: телефон, который видели на одном компьютере, теперь
    известен и остальным - не нужно каждому набивать базу заново.
    Своё никогда не теряем: чужие записи только добавляют недостающее."""
    try:
        raw = _fetch(update_base_url() + "known_apps.json", timeout=60)
        shared = json.loads(raw.decode("utf-8", "replace"))
        if not isinstance(shared, dict):
            return 0
    except Exception:
        return 0                      # файла нет или нет связи - не беда

    mine = load_known_apps() or {}
    added = 0
    for bundle_id, theirs in shared.items():
        if not isinstance(theirs, dict):
            continue
        ours = mine.get(bundle_id)
        if not isinstance(ours, dict):
            mine[bundle_id] = dict(theirs)
            added += 1
            continue
        if not ours.get("item_id") and theirs.get("item_id"):
            ours["item_id"] = theirs["item_id"]
            ours.pop("no_store_id", None)
            added += 1
        if not ours.get("name") or ours.get("name") == bundle_id:
            if theirs.get("name"):
                ours["name"] = theirs["name"]
        # где кого видели - складываем, это помогает вкладке «удалённые»
        seen = set(ours.get("seen_on") or []) | set(theirs.get("seen_on") or [])
        if seen:
            ours["seen_on"] = sorted(seen)
    if added:
        save_known_apps(mine)
    return added


def export_apps_db() -> dict:
    """Кладёт свою базу на Рабочий стол - чтобы её можно было передать и
    добавить в общую."""
    try:
        target = desktop_dir() / "known_apps.json"
        target.write_text(json.dumps(load_known_apps() or {}, ensure_ascii=False, indent=1),
                          encoding="utf-8")
        reveal_in_finder(str(target))
        return {"ok": True, "path": str(target), "count": len(load_known_apps() or {})}
    except Exception as e:
        return {"ok": False, "error": str(e)}


def check_for_updates() -> None:
    """Тихо смотрит, нет ли версии свежее, и складывает её рядом. Молчит при
    любой беде: без интернета программа обязана работать как обычно."""
    global _update_note
    try:
        base = update_base_url()
        info = json.loads(_fetch(base + "version.json").decode("utf-8"))
        latest = str(info.get("version", ""))
        if not latest or latest <= running_version():
            return
        staging = LOCK_DIR / "update.tmp"
        shutil.rmtree(staging, ignore_errors=True)
        staging.mkdir(parents=True, exist_ok=True)
        # Отпечатки файлов лежат в том же version.json. Скачанный server.py
        # потом запускается, поэтому без совпадения отпечатка обновление не
        # принимается вовсе.
        digests = info.get("sha256") or {}
        for name in ("server.py", "index.html"):
            data = _fetch(base + name)
            if len(data) < 1000:
                return              # подозрительно мало - не берём
            expected = str(digests.get(name, "")).lower().strip()
            actual = hashlib.sha256(data).hexdigest()
            if not expected:
                remember_error("обновление", "в version.json нет отпечатка для "
                               + name + " — обновление не принято")
                return
            if expected != actual:
                remember_error("обновление", "отпечаток " + name + " не совпал: ждали "
                               + expected[:16] + "…, получили " + actual[:16] + "…")
                return
            (staging / name).write_bytes(data)
        (staging / "version.json").write_text(json.dumps(info, ensure_ascii=False), encoding="utf-8")

        # Движок проверяем запуском: сломанное обновление хуже отсутствия.
        check = subprocess.run([PYTHON_EXE, str(staging / "server.py"), "--selftest"],
                               capture_output=True, text=True, timeout=90, **NO_CONSOLE)
        if check.returncode != 0:
            shutil.rmtree(staging, ignore_errors=True)
            return
        # Сначала новое кладём рядом, потом убираем старое: если программу
        # прервать между этими шагами, копия обновления не исчезнет совсем.
        previous = LOCK_DIR / "update.old"
        shutil.rmtree(previous, ignore_errors=True)
        if UPDATE_DIR.exists():
            try:
                UPDATE_DIR.replace(previous)
            except Exception:
                shutil.rmtree(UPDATE_DIR, ignore_errors=True)
        staging.replace(UPDATE_DIR)
        shutil.rmtree(previous, ignore_errors=True)
        _update_note = {"available": True, "version": latest,
                        "notes": str(info.get("notes", ""))}
    except Exception:
        pass


_server = None
_server_port = 0


def restart_with_python(exe: str) -> None:
    """Перезапускает движок другим питоном на том же порту - окно остаётся
    открытым и просто перезагружает страницу."""
    def restart():
        time.sleep(0.8)
        try:
            if _server is not None:
                _server.server_close()
        except Exception:
            pass
        os.environ["SIDEKIT_PYSWITCH"] = "1"
        os.environ["SIDEKIT_HOME"] = str(RESOURCES_DIR)
        target = exe
        if IS_WINDOWS and target.lower().endswith("python.exe"):
            windowless = Path(target).with_name("pythonw.exe")
            if windowless.exists():
                target = str(windowless)
        args = [target, os.path.abspath(__file__), "--port", str(_server_port)]
        try:
            os.execv(target, args)
        except Exception:
            subprocess.Popen(args, **NO_CONSOLE)
            os._exit(0)

    threading.Thread(target=restart, daemon=True).start()


def apply_update_now() -> dict:
    """Перезапускает движок на скачанной версии, не закрывая окно: новый
    занимает тот же порт, поэтому страница просто перезагружается."""
    candidate = UPDATE_DIR / "server.py"
    if not candidate.exists() or _version_of(candidate) <= SERVER_VERSION:
        return {"ok": False, "error": "Обновлять нечего — установлена свежая версия."}

    def restart():
        time.sleep(0.6)             # дать ответу дойти до окна
        try:
            if _server is not None:
                _server.server_close()
        except Exception:
            pass
        os.environ["SIDEKIT_UPDATED"] = "1"
        os.environ["SIDEKIT_HOME"] = str(RESOURCES_DIR)
        args = [GUI_PYTHON_EXE, str(candidate), "--port", str(_server_port)]
        try:
            os.execv(GUI_PYTHON_EXE, args)
        except Exception:
            subprocess.Popen(args, **NO_CONSOLE)
            os._exit(0)

    threading.Thread(target=restart, daemon=True).start()
    return {"ok": True, "version": _version_of(candidate), "port": _server_port}


def update_now() -> dict:
    """Ручное обновление по кнопке «Обновить приложение». Делает то же, что
    фоновый цикл, но прямо сейчас: тянет свежую версию с сервера обновлений и,
    если она новее, перезапускается на неё. Главное отличие от авто-проверки —
    понятный ответ окну на КАЖДЫЙ исход (поставили / уже свежая / не вышло и
    почему), чтобы человек не гадал."""
    try:
        check_for_updates()             # скачает и проверит, если на сервере новее
    except Exception as e:
        remember_error("обновление (вручную)", str(e)[:200])
    candidate = UPDATE_DIR / "server.py"
    if candidate.exists() and _version_of(candidate) > SERVER_VERSION:
        res = apply_update_now()        # перезапуск на скачанную версию
        if res.get("ok"):
            res["message"] = ("Ставлю версию " + str(res.get("version"))
                              + " — окно перезагрузится само.")
        return res
    # Ставить нечего: либо уже свежая, либо скачать/проверить не удалось.
    try:
        info = json.loads(_fetch(update_base_url() + "version.json").decode("utf-8"))
        latest = str(info.get("version", ""))
    except Exception as e:
        return {"ok": False, "error": "Не удалось связаться с сервером обновлений — "
                "проверь интернет и попробуй ещё раз.\n" + str(e)[:150]}
    if latest and latest > SERVER_VERSION:
        return {"ok": False, "error": "На сервере есть версия " + latest + ", но её "
                "не удалось установить — файл не прошёл проверку целостности. "
                "Нажми «Сообщить об ошибке» и пришли отчёт."}
    return {"ok": True, "updated": False,
            "message": "У тебя уже самая свежая версия (" + SERVER_VERSION + ")."}


# Папка для того, что программа доносит себе сама. Внутрь /Applications без
# пароля администратора не записать, поэтому - рядом с данными пользователя.
USER_BIN_DIR = LOCK_DIR / "bin"
LEGACY_NAME = "ipatool-legacy.exe" if IS_WINDOWS else "ipatool-legacy"


IPATOOL_CHOICE_FILE = LOCK_DIR / "ipatool_choice.txt"


def old_macos() -> bool:
    """macOS 10.15 и старше. Свежий ipatool на таких системах падает прямо
    внутри шифрования при входе - выкидывает дамп вместо запроса кода."""
    if not IS_MAC:
        return False
    try:
        parts = [int(x) for x in platform.mac_ver()[0].split(".")[:2] if x.isdigit()]
        return bool(parts) and parts[0] < 11
    except Exception:
        return False


def preferred_ipatool_is_legacy() -> bool:
    try:
        choice = IPATOOL_CHOICE_FILE.read_text(encoding="utf-8").strip()
        if choice in ("legacy", "main"):
            return choice == "legacy"
    except Exception:
        pass
    return old_macos()          # на старых Маках сразу берём проверенный


def remember_ipatool_choice(use_legacy: bool) -> None:
    """Запоминает, какой ipatool на этой машине разговаривает с Apple. У разных
    людей по-разному: свежий сам выбирает сервер Apple и местами получает от
    него 403/404, а старый ходит по постоянному адресу и работает."""
    try:
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        IPATOOL_CHOICE_FILE.write_text("legacy" if use_legacy else "main", encoding="utf-8")
    except Exception:
        pass


ANISETTE_GEN = BIN_DIR / "anisette"
ANISETTE_IPATOOL = BIN_DIR / "ipatool-anisette"


def anisette_ipatool() -> str | None:
    """Наш пересобранный ipatool с anisette. Пока это ЛАБОРАТОРИЯ: старый вход
    Apple глухо блокирует (пустой 403) даже с anisette, настоящий путь -
    GrandSlam, ещё не готов. Поэтому включается только флагом, чтобы боевой
    SideKit работал на обычном ipatool."""
    flag = LOCK_DIR / "anisette_lab.on"
    if IS_MAC and ANISETTE_IPATOOL.exists() and flag.exists():
        return str(ANISETTE_IPATOOL)
    return None


def refresh_anisette() -> bool:
    """Берёт свежее anisette с Мака и кладёт в окружение процесса. ipatool
    подхватит его сам при следующем запуске. Код меняется раз в ~30 c, поэтому
    обновляем прямо перед входом."""
    if not (IS_MAC and ANISETTE_GEN.exists()):
        return False
    try:
        out = subprocess.run([str(ANISETTE_GEN)], capture_output=True, text=True,
                             timeout=20, **NO_CONSOLE)
        data = json.loads(out.stdout or "{}")
        md = data.get("X-Apple-I-MD"); mdm = data.get("X-Apple-I-MD-M")
        if not md or not mdm:
            return False
        srl = data.get("X-Apple-I-SRL-NO", "")
        os.environ["SIDEKIT_ANI_MD"] = md
        os.environ["SIDEKIT_ANI_MDM"] = mdm
        os.environ["SIDEKIT_ANI_SRL"] = srl
        # устойчивый идентификатор машины из серийника
        import hashlib, uuid
        os.environ["SIDEKIT_ANI_DEVID"] = str(
            uuid.UUID(hashlib.md5((srl + " sidekit").encode()).hexdigest())).upper()
        return True
    except Exception as e:
        remember_error("anisette", str(e)[:150])
        return False


def active_ipatool() -> str | None:
    """Тот ipatool, которым работаем сейчас. Важно, чтобы он был один и тот же
    везде: сессия входа хранится в связке ключей в своём формате."""
    # Пропатченный ipatool (2.3.2-sapfix): пробивает 403, которым Apple с осени
    # 2026 глушит старый вход. Он главный, если есть. Обычный проверенно ловит 403.
    fixed = BIN_DIR / ("ipatool-fixed.exe" if IS_WINDOWS else "ipatool-fixed")
    if _good_fixed(fixed):
        return str(fixed)
    user_fixed = USER_BIN_DIR / ("ipatool-fixed.exe" if IS_WINDOWS else "ipatool-fixed")
    if _good_fixed(user_fixed):
        return str(user_fixed)
    # Вшитый бинарник оказался сломанной сборкой (старый Windows-установщик) —
    # докачиваем заведомо рабочий (.gz с проверкой отпечатка) и берём его.
    got = ensure_fixed_ipatool()
    if got and _good_fixed(Path(got)):
        return str(got)
    ani = anisette_ipatool()
    if ani:
        return ani                    # на Маке — наш вход через anisette
    if preferred_ipatool_is_legacy():
        spare = legacy_ipatool() or ensure_legacy_ipatool()
        if spare:
            return str(spare)
    tool = find_tool("ipatool")      # именно поиск на диске, иначе вызов сам себя
    return str(tool) if tool else None


LEGACY_MIN_VERSION = (2, 3, 0)


def _tool_version_tuple(path: Path) -> tuple:
    """Версия ipatool числами. Нужна, чтобы отличить годный запасной от
    устаревшего: 2.2.0 уже не разбирает ответ Apple («unexpected hex digit»)."""
    try:
        result = subprocess.run([str(path), "--version"], capture_output=True,
                                text=True, timeout=30, **NO_CONSOLE)
        text = (result.stdout or result.stderr or "")
        found = re.search(r"(\d+)\.(\d+)\.(\d+)", text)
        return tuple(int(x) for x in found.groups()) if found else (0, 0, 0)
    except Exception:
        return (0, 0, 0)


def _binary_runs(path: Path) -> bool:
    """Проверка запуском. Файл может быть на месте, но не для этого
    процессора - тогда система отвечает «Bad CPU type», и толку от него нет."""
    try:
        result = subprocess.run([str(path), "--version"], capture_output=True,
                                timeout=30, **NO_CONSOLE)
        return result.returncode == 0
    except Exception:
        return False


def legacy_ipatool() -> Path | None:
    """Запасной ipatool 2.3.0. Выручает, когда свежий получает от Apple отказ
    или падает - так бывает на старых macOS."""
    for folder in (USER_BIN_DIR, BIN_DIR):
        candidate = folder / LEGACY_NAME
        if not candidate.exists():
            continue
        if not _binary_runs(candidate):
            continue
        if _tool_version_tuple(candidate) < LEGACY_MIN_VERSION:
            # Слишком старый: запускается, но ответ Apple уже не понимает.
            # Убираем, чтобы на его место скачался годный.
            remember_error("запасной ipatool",
                           "версия " + ".".join(str(x) for x in _tool_version_tuple(candidate))
                           + " устарела — заменяю")
            try:
                candidate.unlink()
            except OSError:
                pass
            continue
        return candidate
    return None


def ensure_legacy_ipatool() -> Path | None:
    """Если запасного рядом нет - скачивает его сам. Так починка доезжает
    обычным обновлением, которое возит только два файла программы."""
    existing = legacy_ipatool()
    if existing:
        return existing
    system = "windows" if IS_WINDOWS else "macos"
    arch = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "amd64"
    # 2.3.0 - последняя версия, которая ещё запускается на старых macOS и уже
    # понимает нынешние ответы Apple. 2.3.2 там падает внутри шифрования,
    # а 2.2.0 не разбирает ответ («unexpected hex digit»).
    url = ("https://github.com/majd/ipatool/releases/download/v2.3.0/"
           f"ipatool-2.3.0-{system}-{arch}.tar.gz")
    try:
        import io, tarfile
        data = _fetch(url, timeout=120)
        USER_BIN_DIR.mkdir(parents=True, exist_ok=True)
        target = USER_BIN_DIR / LEGACY_NAME
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
            member = next((m for m in archive.getmembers()
                           if m.isfile() and "ipatool" in Path(m.name).name), None)
            if member is None:
                return None
            source = archive.extractfile(member)
            if source is None:
                return None
            target.write_bytes(source.read())
        if not IS_WINDOWS:
            os.chmod(target, 0o755)
        return target
    except Exception as e:
        remember_error("докачка запасного ipatool", str(e))
        return None


# Рабочий ipatool (sapfix) — пробивает 403, которым Apple с осени 2026 глушит
# старый вход. Возится не обновлением (оно тащит только 2 файла), а докачкой
# по адресу репозитория, с проверкой отпечатка.
# Отпечатки РАСПАКОВАННЫХ бинарников (рабочий ipatool bmrng, main-d5d0b56, с
# ActionSignature). На сервере лежат сжатыми (.gz), чтобы влезть в веб-загрузку
# GitHub (< 25 МБ); движок распакует и сверит отпечаток именно распакованного.
# Официальный ipatool 2.6.0 (majd, 13.09.2026) — кросс-платформенный фикс входа
# под новый GSA/SAP Apple (осень 2026). Старый bmrng-билд (main-d5d0b56) с
# октября 2026 перестал входить (Apple снова сменила ответ), а bmrng ушёл в
# Mac-only (CommerceKit). Официальный 2.6.0 работает и на Windows. Отпечатки —
# РАСПАКОВАННЫХ бинарников из релиза, сверены с официальными .sha256sum.
# Официальный ipatool 2.7.0 (majd, 09.10.2026). Apple 12.10 снова сменила вход:
# auth-эндпоинт стал отдавать HTTP 302 без Location — 2.6.0 это не разбирал
# («no usable authentication response»). 2.7.0 чинит. Отпечатки РАСПАКОВАННЫХ
# бинарников, сверены с официальными .sha256sum.
FIXED_IPATOOL_SHA = {
    # ipatool 2.8.1 (majd, 11.11.2026), собран нами из исходников: Apple в ноябре
    # снова сменила вход, 2.7.0 получал «something went wrong» (12.12.2026).
    # 281k = 2.8.1 + полка SideKit (SIDEKIT_SHELF_DIR) + замеры (SIDEKIT_TIMINGS).
    # 281m = + файловая связка + встроенный список стран (Apple 404 с РФ-адресов).
    # Каждая пересборка — НОВОЕ имя: старые версии ждут свой отпечаток.
    "ipatool-281m-mac-arm64": "e8852d199532040d1636ae9ddb310b7ef1478cba493659426a3449fd465c2045",
    "ipatool-281m-mac-amd64": "66bd7a6bc8d50c11cca82332bfc8b4eeab5885ddc26c7f1611ca09490aa923d6",
    "ipatool-281m.exe":       "2fc34865ecff2f570c29d82ec0056bc8d3b1120b41d5dc00b23b7d3004833239",
}

# Заведомо рабочие отпечатки. Движок доверяет вшитому файлу ТОЛЬКО если его
# отпечаток здесь. Переподписанных хешей больше нет: лаунчер теперь НЕ трогает
# уже подписанный бинарник (а официальный ipatool подписан линкером), так что
# отпечаток остаётся чистым и совпадает с тем, что качается с зеркала.
_KNOWN_GOOD_FIXED = set(FIXED_IPATOOL_SHA.values())
_good_fixed_cache: dict = {}


def _good_fixed(path: Path) -> bool:
    """True, только если файл на месте И его отпечаток — из списка заведомо
    рабочих. Отпечаток считается один раз на (путь, размер, дату)."""
    try:
        if not path.exists():
            return False
        st = path.stat()
        key = (str(path), st.st_size, int(st.st_mtime))
        if key in _good_fixed_cache:
            return _good_fixed_cache[key]
        import hashlib
        good = hashlib.sha256(path.read_bytes()).hexdigest() in _KNOWN_GOOD_FIXED
        _good_fixed_cache.clear()
        _good_fixed_cache[key] = good
        return good
    except Exception:
        return False


def _fixed_ipatool_asset() -> str:
    """Имя файла рабочего ipatool под эту машину (архитектура важна)."""
    if IS_WINDOWS:
        return "ipatool-281m.exe"
    arch = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "amd64"
    return "ipatool-281m-mac-" + arch


def ensure_fixed_ipatool() -> Path | None:
    """Кладёт рабочий ipatool в папку данных, если его ещё нет на этой машине.
    Качает сжатый .gz с адреса обновлений, распаковывает, сверяет отпечаток."""
    bundled = BIN_DIR / ("ipatool-fixed.exe" if IS_WINDOWS else "ipatool-fixed")
    if _good_fixed(bundled):
        return bundled                      # рабочий bmrng уже в комплекте (Мак)
    dst = USER_BIN_DIR / ("ipatool-fixed.exe" if IS_WINDOWS else "ipatool-fixed")
    name = _fixed_ipatool_asset()
    want = FIXED_IPATOOL_SHA[name]
    import hashlib, gzip
    if dst.exists():
        try:
            if hashlib.sha256(dst.read_bytes()).hexdigest() == want:
                return dst
        except Exception:
            pass
    # Качаем по цепочке источников. Зеркало на своём VPS — ПЕРВЫМ: в РФ оно
    # быстрее GitHub, и GitHub при веб-заливке иногда ОБРЕЗАЕТ большой .gz
    # (файл скачивается, но не распаковывается — так «слетал» вход на винде).
    # GitHub остаётся запасным на случай, если VPS недоступен.
    sources = [GUARD_URL + "/bin/" + name + ".gz", UPDATE_BASE + name + ".gz"]
    errs = []
    for url in sources:
        where = "зеркало" if url.startswith(GUARD_URL) else "GitHub"
        try:
            packed = _fetch(url, timeout=300)
            data = gzip.decompress(packed)          # битый/обрезанный .gz упадёт здесь
            if hashlib.sha256(data).hexdigest() != want:
                errs.append(where + ": отпечаток не совпал")
                continue
            USER_BIN_DIR.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
            if not IS_WINDOWS:
                os.chmod(dst, 0o755)
            return dst
        except Exception as e:
            errs.append(where + ": " + str(e)[:100])
            continue
    # Все причины, а не последняя: раньше 404 GitHub прятал настоящую —
    # «отпечаток не совпал» на зеркале.
    remember_error("докачка рабочего ipatool " + name, "; ".join(errs) or "не удалось ни с зеркала, ни с GitHub")
    return None


_recent_errors: list = []


def remember_error(where: str, text: str) -> None:
    """Запоминает последние неудачи для отчёта. Пароль сюда не попадает:
    записывается только то, что ответила Apple или система."""
    if not text:
        return
    _recent_errors.append(time.strftime("%H:%M:%S") + " · " + where + " · " + text.strip()[:1500])
    del _recent_errors[:-15]


def update_note() -> dict:
    """Есть ли рядом версия свежее той, что работает сейчас. Считается по
    файлам, а не по памяти: обновление могло скачаться в прошлый запуск."""
    candidate = UPDATE_DIR / "server.py"
    version = _version_of(candidate) if candidate.exists() else ""
    if not version or version <= SERVER_VERSION:
        return {}
    notes = ""
    try:
        notes = str(json.loads((UPDATE_DIR / "version.json").read_text(encoding="utf-8")).get("notes", ""))
    except Exception:
        pass
    return {"available": True, "version": version, "notes": notes}


def active_index_html() -> Path:
    """Интерфейс из обновления - но только если это обновление действительно
    новее нас. Иначе после вселения обновления в папку программы рядом
    оставалась старая копия, и окно продолжало показывать её."""
    updated = UPDATE_DIR / "index.html"
    if updated.exists() and _version_of(UPDATE_DIR / "server.py") > SERVER_VERSION:
        return updated
    return INDEX_HTML


def _decimal_size(num: float) -> str:
    """Гигабайты так, как их считает Apple: 1 ГБ = 1000 МБ. Иначе 128-гиговый
    телефон показывал бы 119, и цифры не сходились бы с самим iPhone."""
    for unit in ("Б", "КБ", "МБ", "ГБ", "ТБ"):
        if num < 1000 or unit == "ТБ":
            return f"{num:.1f} {unit}"
        num /= 1000
    return str(num)


def _human_size(num: float) -> str:
    for unit in ("Б", "КБ", "МБ", "ГБ", "ТБ"):
        if num < 1024 or unit == "ТБ":
            return f"{num:.1f} {unit}"
        num /= 1024
    return str(num)


def _tool_version(path) -> str:
    try:
        out = subprocess.run([str(path), "--version"], capture_output=True,
                             text=True, timeout=20, **NO_CONSOLE)
        return (out.stdout or out.stderr or "").strip().splitlines()[0][:80]
    except Exception as e:
        return "не отвечает (" + str(e)[:60] + ")"


def _reachable(url: str) -> str:
    """Достаём ли мы нужные сайты. Без этого невозможно отличить «программа
    сломалась» от «интернет до этого адреса не доходит»."""
    try:
        started = time.time()
        _fetch(url, timeout=12)
        return "доступен (" + str(int((time.time() - started) * 1000)) + " мс)"
    except Exception as e:
        return "НЕДОСТУПЕН — " + str(e)[:120]


_DIAGNOSE_SCRIPT = r'''
import asyncio, inspect, json, sys

async def main():
    out = {}
    try:
        from pymobiledevice3.usbmux import list_devices
        devices = list_devices()
        if inspect.iscoroutine(devices):
            devices = await devices
        devices = list(devices)
        out["usbmux"] = {"ok": True, "count": len(devices),
                         "serials": [getattr(d, "serial", "?") for d in devices][:5]}
    except Exception as e:
        out["usbmux"] = {"ok": False, "error": type(e).__name__ + ": " + str(e)[:180]}

    serial = sys.argv[1] or None
    if not serial and out.get("usbmux", {}).get("serials"):
        serial = out["usbmux"]["serials"][0]

    if serial:
        try:
            from pymobiledevice3.lockdown import create_using_usbmux
            lockdown = create_using_usbmux(serial=serial)
            if inspect.iscoroutine(lockdown):
                lockdown = await lockdown
            out["trust"] = {"ok": True}
            out["ios"] = {"ok": True, "version": lockdown.product_version,
                          "model": lockdown.product_type,
                          "name": (lockdown.short_info or {}).get("DeviceName", "")}
            try:
                from pymobiledevice3.services.installation_proxy import InstallationProxyService
                proxy = InstallationProxyService(lockdown)
                # calculate_sizes=False принципиально: подсчёт размеров на
                # телефоне с сотнями приложений тянется минутами.
                apps = proxy.get_apps(application_type="User", calculate_sizes=False)
                if inspect.iscoroutine(apps):
                    apps = await apps
                out["installation_proxy"] = {"ok": True, "count": len(apps)}
            except Exception as e:
                out["installation_proxy"] = {"ok": False, "error": str(e)[:200]}
        except Exception as e:
            message = str(e)[:200]
            lowered = message.lower()
            out["trust"] = {"ok": False, "error": message,
                            "needs_trust": ("pair" in lowered or "trust" in lowered)}
            out["ios"] = {"ok": False, "error": "не дошли до этого шага"}
            out["installation_proxy"] = {"ok": False, "error": "не дошли до этого шага"}
    else:
        for key in ("trust", "ios", "installation_proxy"):
            out[key] = {"ok": False, "error": "телефон не найден"}
    print(json.dumps(out, ensure_ascii=False))

asyncio.run(main())
'''


_DEVICE_INFO_SCRIPT = r'''
import asyncio, inspect, json, sys
from pymobiledevice3.lockdown import create_using_usbmux

async def main():
    udid = sys.argv[1] or None
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown):
        lockdown = await lockdown

    async def value(domain=None, key=None):
        try:
            got = lockdown.get_value(domain=domain, key=key)
            if inspect.iscoroutine(got):
                got = await got
            return got
        except Exception:
            return None

    info = await value() or {}
    disk = await value("com.apple.disk_usage") or {}
    battery = await value("com.apple.mobile.battery") or {}
    wifi = await value("com.apple.mobile.wireless_lockdown", "EnableWifiConnections")

    out = {"main": {k: info.get(k) for k in (
        "DeviceName", "ProductType", "ProductVersion", "BuildVersion", "ModelNumber",
        "RegionInfo", "SerialNumber", "UniqueDeviceID", "DeviceColor", "DeviceEnclosureColor",
        "WiFiAddress", "BluetoothAddress", "InternationalMobileEquipmentIdentity",
        "InternationalMobileEquipmentIdentity2", "CPUArchitecture", "HardwareModel",
        "ActivationState", "PasswordProtected", "TimeZone", "FirmwareVersion",
    ) if info.get(k) is not None},
        "disk": {k: disk.get(k) for k in (
            "TotalDiskCapacity", "TotalDataCapacity", "TotalDataAvailable",
            "TotalSystemCapacity", "TotalSystemAvailable",
            "AmountDataAvailable", "AmountDataReserved", "AmountRestoreAvailable",
        ) if disk.get(k) is not None},
        "battery": {k: battery.get(k) for k in (
            "BatteryCurrentCapacity", "BatteryIsCharging", "ExternalConnected",
        ) if battery.get(k) is not None},
        "wifi_enabled": bool(wifi)}

    # Здоровье батареи лежит отдельно и не на всех прошивках доступно.
    try:
        from pymobiledevice3.services.diagnostics import DiagnosticsService
        service = DiagnosticsService(lockdown)
        got = service.get_battery()
        if inspect.iscoroutine(got):
            got = await got
        if isinstance(got, dict):
            out["battery"].update({k: got.get(k) for k in (
                "CycleCount", "NominalChargeCapacity", "DesignCapacity",
                "BatteryHealth", "UpdatedBatteryStatus") if got.get(k) is not None})
    except Exception:
        pass
    print(json.dumps(out, ensure_ascii=False, default=str))

asyncio.run(main())
'''


# Телефон называет себя «iPhone15,4» и говорит «arm64e» - это тип ядра, а не
# имя чипа. Человеку нужны «iPhone 15» и «A16 Bionic», поэтому держим табличку.
# Чего в ней нет - показываем как есть, выдумывать не будем.
DEVICE_MODELS = {
    "iPhone12,1": ("iPhone 11", "A13 Bionic"),
    "iPhone12,3": ("iPhone 11 Pro", "A13 Bionic"),
    "iPhone12,5": ("iPhone 11 Pro Max", "A13 Bionic"),
    "iPhone12,8": ("iPhone SE (2-го поколения)", "A13 Bionic"),
    "iPhone13,1": ("iPhone 12 mini", "A14 Bionic"),
    "iPhone13,2": ("iPhone 12", "A14 Bionic"),
    "iPhone13,3": ("iPhone 12 Pro", "A14 Bionic"),
    "iPhone13,4": ("iPhone 12 Pro Max", "A14 Bionic"),
    "iPhone14,2": ("iPhone 13 Pro", "A15 Bionic"),
    "iPhone14,3": ("iPhone 13 Pro Max", "A15 Bionic"),
    "iPhone14,4": ("iPhone 13 mini", "A15 Bionic"),
    "iPhone14,5": ("iPhone 13", "A15 Bionic"),
    "iPhone14,6": ("iPhone SE (3-го поколения)", "A15 Bionic"),
    "iPhone14,7": ("iPhone 14", "A15 Bionic"),
    "iPhone14,8": ("iPhone 14 Plus", "A15 Bionic"),
    "iPhone15,2": ("iPhone 14 Pro", "A16 Bionic"),
    "iPhone15,3": ("iPhone 14 Pro Max", "A16 Bionic"),
    "iPhone15,4": ("iPhone 15", "A16 Bionic"),
    "iPhone15,5": ("iPhone 15 Plus", "A16 Bionic"),
    "iPhone16,1": ("iPhone 15 Pro", "A17 Pro"),
    "iPhone16,2": ("iPhone 15 Pro Max", "A17 Pro"),
    "iPhone17,1": ("iPhone 16 Pro", "A18 Pro"),
    "iPhone17,2": ("iPhone 16 Pro Max", "A18 Pro"),
    "iPhone17,3": ("iPhone 16", "A18"),
    "iPhone17,4": ("iPhone 16 Plus", "A18"),
    "iPhone17,5": ("iPhone 16e", "A18"),
}


def device_info(udid: str | None) -> dict:
    """Подробности о телефоне: модель, прошивка, серийный номер, память,
    батарея. Всё это телефон рассказывает сам, спрашивать Apple не нужно."""
    answer = _run_device_script(_DEVICE_INFO_SCRIPT, udid, timeout=90)
    if not answer:
        return {"ok": False, "error": "Телефон не ответил. Проверь кабель и разблокируй его."}

    main = answer.get("main") or {}
    disk = answer.get("disk") or {}
    battery = answer.get("battery") or {}

    # Телефон отдаёт два «свободно». TotalDataAvailable считает и то, что iOS
    # при нужде вычистит сам (кэши, выгружаемые приложения) - у меня это дало
    # 77 ГБ там, где на телефоне 4. Настоящее свободное место - AmountDataAvailable.
    total = disk.get("TotalDiskCapacity") or disk.get("TotalDataCapacity") or 0
    free = disk.get("AmountDataAvailable") or 0
    used = max(0, total - free)


    rows = []
    def add(label, value):
        if value not in (None, "", {}):
            rows.append({"label": label, "value": str(value)})

    add("Название", main.get("DeviceName"))
    identifier = main.get("ProductType") or ""
    friendly, chip = DEVICE_MODELS.get(identifier, ("", ""))
    add("Модель", (friendly + " (" + identifier + ")") if friendly else identifier)
    add("Номер модели", " ".join(x for x in (main.get("ModelNumber"), main.get("RegionInfo")) if x))
    add("iOS", (str(main.get("ProductVersion") or "") + " (" + str(main.get("BuildVersion") or "") + ")").strip())
    add("Серийный номер", main.get("SerialNumber"))
    add("UDID", main.get("UniqueDeviceID"))
    add("IMEI", main.get("InternationalMobileEquipmentIdentity"))
    add("IMEI 2", main.get("InternationalMobileEquipmentIdentity2"))
    add("Процессор", chip or main.get("CPUArchitecture"))
    add("Wi-Fi адрес", main.get("WiFiAddress"))
    add("Bluetooth", main.get("BluetoothAddress"))
    add("Активирован", "да" if main.get("ActivationState") == "Activated" else main.get("ActivationState"))
    add("Код-пароль", "стоит" if main.get("PasswordProtected") else "нет")
    add("Часовой пояс", main.get("TimeZone"))
    add("Работа по Wi-Fi", "разрешена" if answer.get("wifi_enabled") else "выключена")

    charge = battery.get("BatteryCurrentCapacity")
    if charge is not None:
        state = "заряжается" if battery.get("BatteryIsCharging") else "не заряжается"
        add("Батарея", str(charge) + "% · " + state)
    if battery.get("CycleCount"):
        add("Циклов зарядки", battery.get("CycleCount"))
    nominal, design = battery.get("NominalChargeCapacity"), battery.get("DesignCapacity")
    if nominal and design:
        add("Здоровье батареи", str(round(100 * nominal / design)) + "% от заводской")

    return {
        "ok": True,
        "rows": rows,
        "wifi_enabled": bool(answer.get("wifi_enabled")),
        "storage": {
            "total": total,
            "used": used,
            "free": free,
            # Apple считает память десятичными гигабайтами - поэтому на коробке
            # 128 ГБ. Считаем так же, иначе цифры не сойдутся с самим телефоном.
            "total_text": _decimal_size(total),
            "used_text": _decimal_size(used),
            "free_text": _decimal_size(free),
            "percent": round(100 * used / total) if total else 0,
        },
        "battery": {
            "percent": battery.get("BatteryCurrentCapacity"),
            "charging": bool(battery.get("BatteryIsCharging")),
            "health": (round(100 * battery["NominalChargeCapacity"] / battery["DesignCapacity"])
                       if battery.get("NominalChargeCapacity") and battery.get("DesignCapacity") else None),
            "cycles": battery.get("CycleCount"),
        },
    }


_ENABLE_WIFI_SCRIPT = r'''
import asyncio, inspect, json, sys
from pymobiledevice3.lockdown import create_using_usbmux

async def main():
    udid = sys.argv[1] or None
    lockdown = create_using_usbmux(serial=udid) if udid else create_using_usbmux()
    if inspect.iscoroutine(lockdown): lockdown = await lockdown
    result = lockdown.set_value(True, domain="com.apple.mobile.wireless_lockdown",
                                key="EnableWifiConnections")
    if inspect.iscoroutine(result): result = await result
    check = lockdown.get_value(domain="com.apple.mobile.wireless_lockdown",
                               key="EnableWifiConnections")
    if inspect.iscoroutine(check): check = await check
    print(json.dumps({"enabled": bool(check)}))

asyncio.run(main())
'''


WIFI_DONE_FILE = LOCK_DIR / "wifi_enabled_for.json"
# Включается по-местному: файл есть - разрешаем телефонам работу по Wi-Fi сами,
# файла нет - не трогаем чужие телефоны вовсе. Программа у всех одна, а
# поведение у каждого своё.
AUTO_WIFI_FLAG = LOCK_DIR / "auto_wifi.on"
_wifi_lock = threading.Lock()


def _wifi_done() -> set:
    try:
        return set(json.loads(WIFI_DONE_FILE.read_text(encoding="utf-8")))
    except Exception:
        return set()


def _remember_wifi_done(udid: str) -> None:
    try:
        done = _wifi_done()
        done.add(udid)
        LOCK_DIR.mkdir(parents=True, exist_ok=True)
        WIFI_DONE_FILE.write_text(json.dumps(sorted(done)), encoding="utf-8")
    except Exception:
        pass


def auto_enable_wifi(udid: str) -> None:
    """Пока телефон на кабеле - разрешаем ему отвечать и по Wi-Fi. Делается
    один раз на телефон: дальше он остаётся в списке и без провода, что
    выручает, когда разъём работает через раз."""
    if not AUTO_WIFI_FLAG.exists():
        return                      # на этом компьютере не включено
    if not udid or udid in _wifi_done():
        return
    if _download_state.get("running") or _install_state.get("running") or _login_running:
        return                      # не лезем, пока человек занят делом
    if not _wifi_lock.acquire(blocking=False):
        return
    try:
        answer = _run_device_script(_ENABLE_WIFI_SCRIPT, udid, timeout=60)
        if answer and answer.get("enabled"):
            _remember_wifi_done(udid)
    except Exception:
        pass
    finally:
        _wifi_lock.release()


def enable_wifi_connections(udid: str | None) -> dict:
    """Разрешает телефону отвечать по Wi-Fi. Нужно один раз, пока он на
    кабеле: дальше он остаётся в списке и без провода. Особенно выручает,
    когда разъём работает через раз."""
    answer = _run_device_script(_ENABLE_WIFI_SCRIPT, udid, timeout=90)
    if not answer:
        return {"ok": False, "error": "Телефон не ответил. Подключи его кабелем, "
                                      "разблокируй и попробуй ещё раз."}
    if not answer.get("enabled"):
        return {"ok": False, "error": "Телефон не принял настройку."}
    return {"ok": True}


def diagnose(udid: str | None = None) -> dict:
    """Проверка цепочки по звеньям: драйвер → usbmux → доверие → версия iOS →
    список приложений → ipatool. Показывает, на каком именно шаге обрыв."""
    steps = []

    def add(name, ok, detail):
        steps.append({"name": name, "ok": bool(ok), "detail": str(detail)[:400]})

    # Сначала спрашиваем телефон: если он отвечает, значит драйвер на месте,
    # как бы ни называлась служба. Ругаться на название службы, когда всё
    # работает, - худший вид ложной тревоги.
    answer = _run_device_script(_DIAGNOSE_SCRIPT, udid, timeout=120) or {}
    usbmux = answer.get("usbmux") or {}
    phone_visible = bool(usbmux.get("ok") and usbmux.get("count"))

    if IS_WINDOWS:
        detail, ok = "", phone_visible
        if phone_visible:
            detail = "работает (телефон виден)"
        else:
            found_service = ""
            for name in ("Apple Mobile Device Service", "AppleMobileDeviceService",
                         "Apple Mobile Device Process"):
                try:
                    service = subprocess.run(["sc", "query", name], capture_output=True,
                                             text=True, timeout=20, **NO_CONSOLE)
                    if service.returncode == 0:
                        found_service = name + (" — работает" if "RUNNING" in service.stdout.upper()
                                                else " — остановлена")
                        ok = "RUNNING" in service.stdout.upper()
                        break
                except Exception:
                    pass
            if not found_service:
                # Современная «Apple Devices» из магазина не заводит старую
                # службу. Раз она (или iTunes) стоит - драйверы есть, а телефон
                # просто не подключён.
                installed_apple = ""
                try:
                    probe = subprocess.run(
                        ["powershell", "-NoProfile", "-Command",
                         "$a=@(); if (Get-AppxPackage -Name AppleInc.AppleDevices -ErrorAction "
                         "SilentlyContinue) { $a += 'Apple Devices' }; "
                         "if (Get-ItemProperty HKLM:\\SOFTWARE\\Microsoft\\Windows\\CurrentVersion"
                         "\\Uninstall\\*, HKLM:\\SOFTWARE\\WOW6432Node\\Microsoft\\Windows"
                         "\\CurrentVersion\\Uninstall\\* -ErrorAction SilentlyContinue | "
                         "Where-Object { $_.DisplayName -like '*iTunes*' }) { $a += 'iTunes' }; "
                         "$a -join ', '"],
                        capture_output=True, text=True, timeout=60, **NO_CONSOLE)
                    installed_apple = (probe.stdout or "").strip()
                except Exception:
                    pass
                if installed_apple:
                    found_service = ("установлено: " + installed_apple
                                     + " — телефон сейчас не подключён")
                    ok = True
            detail = found_service or ("драйверов Apple не найдено — поставь «Apple Devices» "
                                       "из Microsoft Store и подключи телефон кабелем")
        add("Драйвер Apple", ok, detail)
    else:
        add("Драйвер Apple", True, "в macOS встроен")

    wifi_only = [d for d in (list_devices().get("devices") or []) if d.get("over_wifi")]
    if wifi_only:
        add("Подключение по Wi-Fi", True,
            "доступно: " + ", ".join(d.get("name", "?") for d in wifi_only[:3]))
    add("usbmux (видит ли компьютер телефон)", usbmux.get("ok") and usbmux.get("count"),
        ("найдено устройств: " + str(usbmux.get("count"))) if usbmux.get("ok") and usbmux.get("count")
        else ("телефон не подключён или кабель только для зарядки" if usbmux.get("ok")
              else usbmux.get("error", "библиотека не ответила")))

    trust = answer.get("trust") or {}
    add("Доверие телефона", trust.get("ok"),
        "подтверждено" if trust.get("ok")
        else (trust.get("error", "нет данных")
              + (" — разблокируй телефон и нажми «Доверять»" if trust.get("needs_trust") else "")))

    ios = answer.get("ios") or {}
    add("Версия iOS", ios.get("ok"),
        (str(ios.get("name", "")) + " · iOS " + str(ios.get("version", "")) + " · " + str(ios.get("model", "")))
        if ios.get("ok") else ios.get("error", "нет данных"))

    proxy = answer.get("installation_proxy") or {}
    add("Список приложений (installation_proxy)", proxy.get("ok"),
        ("приложений: " + str(proxy.get("count"))) if proxy.get("ok")
        else proxy.get("error", "нет данных"))

    # 6. ipatool
    tool = active_ipatool()
    if tool:
        version = _tool_version(tool)
        auth = ipatool_auth_status()
        add("ipatool", True, version + " · вход: "
            + ("выполнен " + str(auth.get("email", "")) if auth.get("logged_in") else "не выполнен"))
    else:
        add("ipatool", False, "не найден")

    broken = next((x["name"] for x in steps if not x["ok"]), None)
    return {"ok": True, "steps": steps, "first_problem": broken}


_report_job: dict = {"running": False, "done": False}


_diagnose_job: dict = {"running": False, "done": False}


def start_diagnose(udid: str | None) -> dict:
    if _diagnose_job.get("running"):
        return {"ok": True, "started": True, "already": True}
    _diagnose_job.update({"running": True, "done": False, "steps": [], "first_problem": None})

    def work():
        try:
            result = diagnose(udid)
        except Exception as e:
            result = {"steps": [{"name": "Проверка", "ok": False, "detail": str(e)}],
                      "first_problem": "Проверка"}
        _diagnose_job.update({"running": False, "done": True,
                              "steps": result.get("steps", []),
                              "first_problem": result.get("first_problem")})

    threading.Thread(target=work, daemon=True).start()
    return {"ok": True, "started": True}


def start_report() -> dict:
    """Отчёт собирается в фоне. На Windows он занимает до полуминуты (опрос
    телефона, проверка связи), и окно успевало оборвать запрос - кнопка
    выглядела нерабочей."""
    if _report_job.get("running"):
        return {"ok": True, "started": True, "already": True}
    _report_job.update({"running": True, "done": False, "path": None, "error": None})

    def work():
        try:
            result = build_report()
        except Exception as e:
            result = {"ok": False, "error": str(e)}
        _report_job.update({"running": False, "done": True,
                            "path": result.get("path"), "error": result.get("error"),
                            "ok": result.get("ok")})

    threading.Thread(target=work, daemon=True).start()
    return {"ok": True, "started": True}


def report_state() -> dict:
    return dict(_report_job)


def build_report() -> dict:
    """Собирает подробную картину компьютера в один файл на Рабочем столе.
    Пароли и содержимое приложений сюда не попадают - только то, что нужно,
    чтобы понять причину неполадки, не переспрашивая по десять раз."""
    L = ["Отчёт SideKit", "Время: " + time.strftime("%Y-%m-%d %H:%M:%S"), ""]

    L.append("== ПРОГРАММА ==")
    L.append("Версия движка: " + SERVER_VERSION)
    L.append("Работает версия: " + running_version())
    note = update_note()
    L.append("Скачанное обновление: " + (note.get("version") if note else "нет"))
    L.append("Папка программы: " + str(RESOURCES_DIR))
    L.append("Папка данных: " + str(LOCK_DIR))
    L.append("Интерфейс: " + str(active_index_html()))
    L.append("Адрес обновлений: " + update_base_url())
    L.append("Сам разрешает работу по Wi-Fi: "
             + ("да" if AUTO_WIFI_FLAG.exists() else "нет"))

    L += ["", "== КОМПЬЮТЕР =="]
    L.append("Система: " + platform.platform())
    L.append("Разрядность и процессор: " + platform.machine() + " · " + (platform.processor() or "—"))
    try:
        L.append("Ядер: " + str(os.cpu_count()))
    except Exception:
        pass
    try:
        usage = shutil.disk_usage(str(Path.home()))
        L.append("Диск: свободно " + _human_size(usage.free) + " из " + _human_size(usage.total))
    except Exception:
        pass
    try:
        if IS_MAC:
            memory = subprocess.run(["sysctl", "-n", "hw.memsize"], capture_output=True,
                                    text=True, timeout=10).stdout.strip()
            if memory.isdigit():
                L.append("Оперативная память: " + _human_size(int(memory)))
            model = subprocess.run(["sysctl", "-n", "hw.model"], capture_output=True,
                                   text=True, timeout=10).stdout.strip()
            if model:
                L.append("Модель Мака: " + model)
        elif IS_WINDOWS:
            class MemoryStatus(ctypes.Structure):
                _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                            ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                            ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                            ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                            ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]
            info = MemoryStatus()
            info.dwLength = ctypes.sizeof(MemoryStatus)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(info)):
                L.append("Оперативная память: " + _human_size(info.ullTotalPhys)
                         + " (свободно " + _human_size(info.ullAvailPhys) + ")")
    except Exception:
        pass
    L.append("Имя пользователя в системе: " + (os.environ.get("USER") or os.environ.get("USERNAME") or "—"))
    L.append("Язык и кодировка: " + str(locale.getdefaultlocale()) + " · " + sys.getfilesystemencoding())

    L += ["", "== PYTHON =="]
    L.append("Сейчас работает на: " + sys.version.split()[0] + " (" + sys.executable + ")")
    try:
        pip_version = subprocess.run([sys.executable, "-m", "pip", "--version"],
                                     capture_output=True, text=True, timeout=30, **NO_CONSOLE)
        L.append("pip: " + (pip_version.stdout or pip_version.stderr).strip()[:120])
    except Exception as e:
        L.append("pip: не отвечает (" + str(e)[:60] + ")")
    L.append("Все Python на компьютере:")
    for exe in python_candidates():
        version = ".".join(str(x) for x in interpreter_version(exe))
        L.append("  " + exe + " — " + version
                 + (" · библиотека есть" if interpreter_has_library(exe) else " · библиотеки нет"))

    L += ["", "== СОСТАВНЫЕ ЧАСТИ =="]
    main_tool = active_ipatool()
    L.append("ipatool: " + (str(main_tool) + " · " + _tool_version(main_tool) if main_tool else "НЕ НАЙДЕН"))
    spare = legacy_ipatool()
    L.append("запасной ipatool: " + (str(spare) + " · " + _tool_version(spare) if spare else "нет (докачается при нужде)"))
    L.append("zsign: " + (str(find_tool("zsign")) if find_tool("zsign") else "нет (для App Store не нужен)"))
    try:
        import pymobiledevice3
        version = getattr(pymobiledevice3, "__version__", "версия неизвестна")
        L.append("библиотека pymobiledevice3: есть, " + str(version))
    except Exception as e:
        L.append("библиотека pymobiledevice3: НЕТ (" + str(e) + ")")

    L += ["", "== СВЯЗЬ =="]
    L.append("GitHub (обновления): " + _reachable(update_base_url() + "version.json"))
    L.append("Apple (вход и скачивание): " + _reachable("https://itunes.apple.com/lookup?id=284882215"))

    L += ["", "== ТЕЛЕФОН =="]
    try:
        L.append("Устройства: " + json.dumps(list_devices(), ensure_ascii=False)[:1500])
    except Exception as e:
        L.append("Устройства: не удалось получить (" + str(e) + ")")
    if IS_WINDOWS:
        try:
            service = subprocess.run(["sc", "query", "Apple Mobile Device Service"],
                                     capture_output=True, text=True, timeout=20, **NO_CONSOLE)
            state = "РАБОТАЕТ" if "RUNNING" in service.stdout.upper() else "не работает"
            L.append("Драйвер Apple (служба): " + (state if service.returncode == 0 else "НЕ УСТАНОВЛЕН"))
        except Exception as e:
            L.append("Драйвер Apple: не удалось проверить (" + str(e)[:60] + ")")
    try:
        L.append("Приложений в памяти программы: " + str(len(load_known_apps() or {})))
    except Exception:
        pass
    state = _read_login_state()
    L.append("Вход в Apple ID: " + ("выполнен, " + str(state.get("email")) if state.get("logged_in") else "не выполнен"))

    L += ["", "== ЦЕПОЧКА ДО ТЕЛЕФОНА =="]
    try:
        for step in diagnose().get("steps", []):
            L.append(("  [ок]   " if step["ok"] else "  [СБОЙ] ") + step["name"] + ": " + step["detail"])
    except Exception as e:
        L.append("  не удалось выполнить проверку: " + str(e)[:200])

    L += ["", "== ПОСЛЕДНИЕ НЕУДАЧИ =="]
    L += _recent_errors or ["(в этом запуске ошибок не записано)"]

    for log in (Path.home() / "Library" / "Logs" / "SideKit.log", LOCK_DIR / "server.log"):
        try:
            if log.exists():
                tail = log.read_text(encoding="utf-8", errors="replace").splitlines()[-200:]
                L += ["", "--- " + str(log) + " (последние строки) ---"] + tail
        except Exception:
            pass

    target = desktop_dir() / ("Отчёт SideKit " + time.strftime("%Y-%m-%d %H-%M") + ".txt")
    try:
        target.write_text("\n".join(L), encoding="utf-8")
    except Exception as e:
        return {"ok": False, "error": "Не получилось сохранить отчёт: " + str(e)}
    reveal_in_finder(str(target))
    return {"ok": True, "path": str(target)}

def main():
    # SideKit now ships its own native window (Contents/MacOS/SideKitUI),
    # and the launcher starts this server for it with SIDEKIT_NATIVE_UI=1.
    # In that mode nothing here should touch a browser: the launcher reads
    # the port out of the lock file and hands it to the native window
    # instead. The browser path stays for running server.py by hand.
    if "--selftest" in sys.argv:
        # Короткая самопроверка для обновлений: файл читается и запускается.
        print("SideKit " + SERVER_VERSION + " — самопроверка пройдена")
        return

    rollback_if_last_boot_failed()
    note_boot_attempt()
    adopt_update_if_ready()
    heal_installed_copy()
    # Скачанную копию убираем только тогда, когда установленная папка уже
    # обновилась. На Маке в /Applications без администратора не записать, и
    # если удалить копию просто потому, что мы из неё запущены, следующий
    # запуск снова стартует со старой версии и качает всё заново - по кругу.
    try:
        staged = UPDATE_DIR / "server.py"
        if staged.exists() and _version_of(RESOURCES_DIR / "server.py") >= _version_of(staged):
            shutil.rmtree(UPDATE_DIR, ignore_errors=True)
    except Exception:
        pass
    switch_python_if_needed()
    # До подъёма сервера остаётся только то, что решает, каким файлом и каким
    # питоном мы работаем: обе проверки читают диск и в сеть не ходят.
    native_ui = os.environ.get("SIDEKIT_NATIVE_UI") == "1"

    existing_url = find_existing_instance_url()
    if existing_url and (UPDATE_DIR / "server.py").exists() \
            and _version_of(UPDATE_DIR / "server.py") > SERVER_VERSION:
        # Рядом лежит версия свежее той, что уже работает. Цепляться к
        # старому движку нельзя - иначе обновление не применится никогда.
        existing_url = None
    if existing_url:
        # SideKit is already running on the SAME version - just point at the
        # FIRST instance instead of starting a second, competing
        # server/process.
        if not native_ui:
            open_ui_window(existing_url)
        return

    # If an older-version server is still lingering in the background
    # (e.g. left over from before an update), tell it to exit so it can't
    # keep silently answering for a newer download.
    shut_down_stale_instance()

    wanted_port = 0
    # Если окно уже открыто, оно стучится по прежнему адресу. Стараемся занять
    # тот же порт, что и в прошлый раз - тогда после перезапуска движка окно
    # продолжает работать, а не смотрит в пустоту.
    try:
        previous = json.loads(LOCK_FILE.read_text(encoding="utf-8")).get("port")
        if isinstance(previous, int) and 1024 < previous < 65536:
            wanted_port = previous
    except Exception:
        pass
    if "--port" in sys.argv:
        try:
            wanted_port = int(sys.argv[sys.argv.index("--port") + 1])
        except Exception:
            wanted_port = 0
    ThreadingHTTPServer.allow_reuse_address = True
    try:
        server = ThreadingHTTPServer(("127.0.0.1", wanted_port), Handler)
    except OSError:
        # Порт мог не успеть освободиться - берём любой свободный.
        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    # Всё небыстрое - после того, как сервер уже слушает: заполнение базы
    # приложений и проверка обновлений не должны задерживать открытие окна.
    def background_chores():
        try:
            seed_known_apps()
        except Exception:
            pass
        try:
            ensure_fixed_ipatool()      # рабочий ipatool на эту машину, если его нет
        except Exception:
            pass
        try:
            guard_register()            # отметиться на рубильнике + узнать вердикт
        except Exception:
            pass
        while True:
            check_for_updates()
            try:
                merge_shared_apps_db()      # запасной путь - файл в хранилище
            except Exception:
                pass
            try:
                sync_apps_db()              # основной путь - свой сервер
            except Exception:
                pass
            try:
                guard_register()            # обновить вердикт рубильника (бан/разбан)
            except Exception:
                pass
            time.sleep(1800)

    threading.Thread(target=background_chores, daemon=True).start()
    # Ловец скачиваний из Apple Configurator (на Маке): забирает .ipa из его кэша.
    if IS_MAC:
        threading.Thread(target=_configurator_watch_loop, daemon=True).start()

    # Дошли до рабочего состояния - значит версия годная, метку снимаем.
    clear_boot_attempt()

    port = server.server_address[1]
    global _server, _server_port
    _server, _server_port = server, port
    write_lock(port)
    url = f"http://127.0.0.1:{port}/"
    threading.Thread(target=_shelf_janitor, daemon=True).start()
    # Ответ «кто вошёл» готовим заранее: окно спросит его первым делом.
    threading.Thread(target=lambda: (time.sleep(0.5), ipatool_auth_status()), daemon=True).start()

    def open_browser():
        time.sleep(0.4)
        open_ui_window(url)

    if not native_ui:
        threading.Thread(target=open_browser, daemon=True).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        remove_lock()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        err = traceback.format_exc()
        try:
            subprocess.run([
                "osascript", "-e",
                f'display alert "SideKit не смог запуститься" message {json.dumps(err[-900:])} as critical',
            ], **NO_CONSOLE)
        except Exception:
            pass
        raise
