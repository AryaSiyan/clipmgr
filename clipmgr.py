#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
clipmgr - Windows-10-style clipboard history (Super+V) for Linux Mint XFCE (X11).

What it does
  * A background daemon records supported text and images, subject to the limits below.
  * Super+V opens a small popup next to the text caret (falls back to the mouse
    pointer when the app does not expose its caret). Super+V again, Esc, or clicking
    anywhere else closes it. Click / Enter on an item pastes it.
  * Pin (star) items to keep them forever, delete single items, or "Clear all".

Why it is light on resources
  * GTK uses XFixes notifications for clipboard changes. Displays without XFixes
    fall back to polling once per second.
  * Image history lives on disk. Thumbnails are created when first displayed.
  * The popup rows are only built while the popup is open.
  * The caret lookup (AT-SPI) only runs when you press the hotkey.

Setup (once)
  sudo apt install gir1.2-keybinder-3.0 xdotool x11-utils gir1.2-atspi-2.0
  python3 clipmgr.py --check              # shows what is available
  python3 clipmgr.py --debug              # try it in a terminal first
  python3 clipmgr.py --install-autostart  # start it at every login

Other commands
  python3 clipmgr.py --toggle             # show/hide popup of the running daemon
                                          # (use this in XFCE Keyboard > Application
                                          #  Shortcuts if you do not want Keybinder)
  python3 clipmgr.py --quit               # stop the daemon
  python3 clipmgr.py --remove-autostart
"""

import base64
import tempfile
import errno
import hashlib
import json
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
import time

# =============================================================================
# SETTINGS - edit these
# =============================================================================
HOTKEY = "<Super>v"          # needs gir1.2-keybinder-3.0; otherwise bind "--toggle" in XFCE
MAX_ITEMS = 25               # un-pinned items kept (pinned items never expire)
MAX_TEXT_CHARS = 1000000     # longer text is ignored
MAX_IMAGE_BYTES = 20 * 1024 * 1024
MAX_IMAGE_PIXELS = 25000000  # 5000x5000; bigger images are ignored (RAM safety)
PERSIST_UNPINNED = False     # False = like Windows 10: only pinned items survive a restart
AUTO_PASTE = True            # send Ctrl+V (Ctrl+Shift+V in terminals) after picking an item
PASTE_DELAY_MS = 130         # wait for focus to return to the old window before pasting
POSITION_MODE = "caret"      # "caret" (-> pointer fallback) | "mouse" | "center"
WIN_WIDTH = 360
LIST_MAX_HEIGHT = 420
THUMB_W = 260
THUMB_H = 110
PREVIEW_LINES = 3
CAPTURE_DELAY_MS = 40        # coalesces bursts of clipboard events
ATSPI_BUDGET_S = 0.25        # max time spent looking for the caret
ATSPI_MAX_NODES = 3000
ATSPI_MAX_CHILDREN = 400     # do not descend into huge lists/tables
TERMINAL_HINTS = ("term", "rxvt", "kitty", "alacritty", "konsole", "tilix",
                  "guake", "tilda", "yakuake", "sakura", "wezterm")
# =============================================================================

TEXT_TARGETS = {"UTF8_STRING", "text/plain;charset=utf-8", "text/plain",
                "STRING", "TEXT", "COMPOUND_TEXT"}
SECRET_HINT = "x-kde-passwordManagerHint"   # set by KeePassXC & co. -> never record
_ID_RE = re.compile(r"^[0-9a-f]{8,64}$")
DEBUG = False


def _log(msg):
    if DEBUG:
        sys.stderr.write("[clipmgr] %s\n" % msg)
        sys.stderr.flush()


# =============================================================================
# stdlib-only helpers (so `--toggle` starts fast, without importing GTK)
# =============================================================================
ICON_PNG = (
    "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"
    "7f8blqZGkT/tLAAAAABJRU5ErkJggg=="
)

def _data_dir():
    base = os.environ.get("XDG_DATA_HOME") or os.path.join(
        os.path.expanduser("~"), ".local", "share")
    return os.path.join(base, "clipmgr")


def _sock_path():
    rt = os.environ.get("XDG_RUNTIME_DIR")
    if rt and os.path.isdir(rt):
        return os.path.join(rt, "clipmgr.sock")
    return "/tmp/clipmgr-%d.sock" % os.getuid()


def _ensure_private_dir(path):
    os.makedirs(path, mode=0o700, exist_ok=True)
    try:
        os.chmod(path, 0o700)
    except OSError:
        pass


def _atomic_write(path, data):
    """Write bytes to path atomically, file mode 0600."""
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".clipmgr-")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def send_command(cmd):
    """Send a one-word command to the running daemon. True if it was delivered."""
    s = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
    s.settimeout(0.2)
    try:
        s.sendto(cmd.encode("ascii"), _sock_path())
        return True
    except OSError:
        return False
    finally:
        s.close()


def acquire_socket():
    """Bind the control socket. Returns None when another daemon already owns it."""
    path = _sock_path()
    s = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
    try:
        s.bind(path)
    except OSError as e:
        if e.errno != errno.EADDRINUSE:
            s.close()
            raise
        # A busy daemon can have a full receive queue. Only a refused
        # connection is proof that its old socket can be reclaimed.
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as probe:
            probe.setblocking(False)
            try:
                probe.sendto(b"ping", path)
            except (ConnectionRefusedError, FileNotFoundError):
                pass
            except OSError:
                s.close()
                return None
            else:
                s.close()
                return None
        try:                              # stale file from a crashed daemon
            os.unlink(path)
        except OSError:
            pass
        s.bind(path)
    try:
        os.chmod(path, 0o600)
    except OSError:
        pass
    s.setblocking(False)
    return s


def _autostart_file():
    base = os.environ.get("XDG_CONFIG_HOME") or os.path.join(
        os.path.expanduser("~"), ".config")
    return os.path.join(base, "autostart", "clipmgr.desktop")


def _install_autostart(script=None):
    script = (script or os.path.abspath(__file__)).replace("%","%%").replace('"','\\"')
    content = (
        "[Desktop Entry]\n"
        "Type=Application\n"
        "Name=Clipboard Manager\n"
        "Icon=clipmgr\n"
        "Comment=Clipboard history (Super+V)\n"
        'Exec="%s" "%s"\n'
        "Terminal=false\n"
        "NoDisplay=true\n"
        "X-GNOME-Autostart-enabled=true\n"
    ) % (sys.executable or "python3", script)
    path = _autostart_file()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    _atomic_write(path,content.encode("utf-8"))
    print("Autostart entry written: %s" % path)
    print("clipmgr will start at your next login (or run it now: python3 %s &)" % script)
    return 0


def _remove_autostart():
    path = _autostart_file()
    try:
        os.unlink(path)
        print("Removed %s" % path)
    except FileNotFoundError:
        print("No autostart entry found.")
    return 0


def _parse_args(argv=None):
    import argparse
    p = argparse.ArgumentParser(
        prog="clipmgr",
        description="Windows-10-style clipboard history (Super+V) for XFCE/X11.")
    p.add_argument("--version",action="version",version="Clipboard Manager 1.1 RC 1")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--install",action="store_true",help="install the app, icon and menu launcher for your account")
    g.add_argument("--show",action="store_true",help="open the popup and start the daemon if needed")
    g.add_argument("--toggle", action="store_true",
                   help="show/hide the popup of the running daemon")
    g.add_argument("--quit", action="store_true", help="stop the running daemon")
    g.add_argument("--check", action="store_true",
                   help="print which optional features are available")
    g.add_argument("--install-autostart", action="store_true",
                   help="start clipmgr automatically at login")
    g.add_argument("--remove-autostart", action="store_true")
    p.add_argument("--debug", action="store_true",
                   help="print what the daemon does (run it from a terminal)")
    return p.parse_args(argv)


def _early_commands(args):
    """Commands that need no GTK. Returns an exit code, or None to continue."""
    if args.install:
        from pathlib import Path
        base=Path(os.environ.get("XDG_DATA_HOME") or Path.home()/".local/share")
        target=base/"clipmgr/clipmgr.py"
        icon=base/"icons/hicolor/256x256/apps/clipmgr.png"
        menu=base/"applications/clipmgr.desktop"
        for path in (target,icon,menu):
            path.parent.mkdir(parents=True,exist_ok=True)
        _atomic_write(str(target),Path(__file__).read_bytes())
        _atomic_write(str(icon),base64.b64decode(ICON_PNG))
        script=str(target).replace("%","%%").replace('"','\\"')
        _atomic_write(str(menu),('[Desktop Entry]\nType=Application\nName=Clipboard Manager\nComment=Find, pin, and paste recently copied text and images.\nKeywords=clipboard;copy;paste;history;\nIcon='+str(icon)+'\n'
                                 'Exec=/usr/bin/python3 "'+script+'" --show\nCategories=Utility;\n').encode())
        login=Path(_autostart_file())
        if login.exists():
            old=login.read_text()
            old=old.replace("Name=Clipboard History", "Name=Clipboard Manager")
            new=re.sub(r"(?m)^Exec=.*$",lambda _: 'Exec=/usr/bin/python3 "'+script+'"',old,count=1)
            _atomic_write(str(login),new.encode())
        print("Installed Clipboard Manager in your application menu.")
        return 0
    if args.show and send_command("show"):
        return 0
    if args.toggle:
        if send_command("toggle"):
            return 0
        sys.stderr.write("clipmgr is not running. Start it with:  python3 %s\n"
                         % os.path.abspath(__file__))
        return 1
    if args.quit:
        if send_command("quit"):
            return 0
        sys.stderr.write("clipmgr is not running.\n")
        return 1
    if args.install_autostart:
        return _install_autostart()
    if args.remove_autostart:
        return _remove_autostart()
    return None


_ARGS = None
if __name__ == "__main__":
    # Set the Linux task name once so process monitors can identify this app.
    try:
        with open("/proc/self/comm", "w") as task_name:
            task_name.write("ClipMgr")
    except OSError:
        pass
    _ARGS = _parse_args()
    DEBUG = _ARGS.debug
    _rc = _early_commands(_ARGS)
    if _rc is not None:
        sys.exit(_rc)
    # We are only an a11y *client*; do not load the accessibility bridge into our own
    # process (saves RAM and a D-Bus connection).
    os.environ["NO_AT_BRIDGE"] = "1"

# =============================================================================
# GTK imports (after the fast CLI path)
# =============================================================================
# This GTK 3 popup only uses 2D widgets. Respect an explicit desktop override.
os.environ.setdefault("GDK_GL", "disable")
try:
    import gi
    gi.require_version("Gtk", "3.0")
    gi.require_version("Gdk", "3.0")
    gi.require_version("GdkPixbuf", "2.0")
    from gi.repository import Gtk, Gdk, GdkPixbuf, GLib, Pango
except (ImportError, ValueError) as _e:
    sys.exit("clipmgr needs PyGObject + GTK3:  sudo apt install python3-gi "
             "gir1.2-gtk-3.0   (%s)" % _e)
try:
    gi.require_version("GdkX11", "3.0")
    from gi.repository import GdkX11  # noqa: F401  (gives Gdk windows get_xid())
except (ImportError, ValueError):
    GdkX11 = None


def _printable(s):
    return "".join(c if (c == "\n" or c.isprintable()) else " " for c in s)


def make_preview(text):
    """Short text for the list row. Never hands a huge string to Pango."""
    head = text[:600]
    lines = []
    for ln in head.splitlines():
        ln = ln.strip().replace("\t", " ")
        if ln:
            lines.append(ln)
        if len(lines) > PREVIEW_LINES:
            break
    if not lines:
        return "(blank)"
    out = "\n".join(lines[:PREVIEW_LINES])
    if len(lines) > PREVIEW_LINES or len(text) > 600:
        out += " \u2026"
    return _printable(out)


# =============================================================================
# History model
# =============================================================================
def text_content(item):
    """Keep the on-disk JSON and pasted text compatible with 1.0."""
    if "packed" in item:
        import zlib
        return zlib.decompress(item["packed"]).decode("utf-8")
    return item["text"]


def text_item(iid, text, encoded=None):
    item = {"id": iid, "kind": "text", "text": text}
    if len(text) >= 65536:
        import zlib
        if encoded is None:
            encoded = text.encode("utf-8")
        packed = zlib.compress(encoded, 1)
        if len(packed) * 4 < len(encoded) * 3:
            item["packed"] = packed
            item["preview"] = make_preview(text)
            del item["text"]
    return item


class Store:
    """Newest-first history. Text lives in RAM, images live on disk."""

    def __init__(self):
        self.dir = _data_dir()
        self.img_dir = os.path.join(self.dir, "images")
        self.json_path = os.path.join(self.dir, "history.json")
        _ensure_private_dir(self.dir)
        _ensure_private_dir(self.img_dir)
        self.items = []
        self._dirty = False
        self._save_src = 0
        self.warning = ""
        self._load()
        if not self.warning:
            self._gc_images()

    # ---- paths ----
    def image_path(self, iid):
        return os.path.join(self.img_dir, iid + ".png")

    def thumb_path(self, iid):
        return os.path.join(self.img_dir, iid + ".t.png")

    # ---- queries ----
    def get(self, iid):
        for it in self.items:
            if it["id"] == iid:
                return it
        return None

    def ordered(self):
        """Pinned first, then everything else, each newest-first."""
        return ([i for i in self.items if i["pinned"]] +
                [i for i in self.items if not i["pinned"]])

    # ---- persistence ----
    def _load(self):
        try:
            with open(self.json_path, "r", encoding="utf-8") as f:
                raw = json.load(f)
        except FileNotFoundError:
            return
        except (OSError, ValueError, RecursionError):
            raw = None
        if not isinstance(raw, list):
            self.warning = "Saved history could not be read. New pins are session-only."
            return
        seen = set()
        for e in raw:
            try:
                iid = str(e["id"])
                if not _ID_RE.fullmatch(iid) or iid in seen:
                    continue
                pinned = bool(e.get("pinned", False))
                if not (pinned or PERSIST_UNPINNED):
                    continue
                if e["kind"] == "text":
                    text = e["text"]
                    if not isinstance(text, str) or not text:
                        continue
                    item = text_item(iid, text)
                elif e["kind"] == "image":
                    if not os.path.isfile(self.image_path(iid)):
                        continue
                    item = {"id": iid, "kind": "image",
                            "w": int(e.get("w", 0)), "h": int(e.get("h", 0))}
                else:
                    continue
                item["ts"] = float(e.get("ts", 0.0))
                item["pinned"] = pinned
                self.items.append(item)
                seen.add(iid)
            except (KeyError, TypeError, ValueError, AttributeError, OverflowError):
                continue
        self.items.sort(key=lambda i: i["ts"], reverse=True)

    def _snapshot(self):
        out = []
        for it in self.items:
            if not (it["pinned"] or PERSIST_UNPINNED):
                continue
            e = {"id": it["id"], "kind": it["kind"], "ts": it["ts"],
                 "pinned": it["pinned"]}
            if it["kind"] == "text":
                e["text"] = text_content(it)
            else:
                e["w"] = it.get("w", 0)
                e["h"] = it.get("h", 0)
            out.append(e)
        return json.dumps(out, ensure_ascii=False, separators=(",", ":"))

    def _changed(self):
        self._dirty = True
        if not self._save_src:
            self._save_src = GLib.timeout_add_seconds(2, self._flush_cb)

    def _flush_cb(self):
        self._save_src = 0
        self.flush_now()
        return False

    def flush_now(self):
        if not self._dirty or self.warning:
            return
        try:
            _atomic_write(self.json_path, self._snapshot().encode("utf-8"))
            self._dirty = False
        except OSError as e:
            _log("could not save history: %s" % e)

    def shutdown(self):
        if self._save_src:
            GLib.source_remove(self._save_src)
            self._save_src = 0
        self.flush_now()
        if not PERSIST_UNPINNED:
            for it in list(self.items):
                if it["kind"] == "image" and not it["pinned"]:
                    self._rm_files(it["id"])

    def _gc_images(self):
        keep = {it["id"] for it in self.items if it["kind"] == "image"}
        try:
            names = os.listdir(self.img_dir)
        except OSError:
            return
        for name in names:
            match = re.fullmatch(r"([0-9a-f]{8,64})(?:\.t)?\.png", name)
            if match and match[1] not in keep:
                try:
                    os.remove(os.path.join(self.img_dir, name))
                except OSError:
                    pass

    def _rm_files(self, iid):
        for p in (self.image_path(iid), self.thumb_path(iid)):
            try:
                os.remove(p)
            except OSError:
                pass

    # ---- mutations ----
    def _touch(self, iid):
        """If iid is already known, move it to the top. Returns True if known."""
        for i, it in enumerate(self.items):
            if it["id"] == iid:
                if i:
                    self.items.insert(0, self.items.pop(i))
                it["ts"] = time.time()
                if i and (it["pinned"] or PERSIST_UNPINNED):
                    self._changed()
                return True
        return False

    def _insert(self, item):
        item["ts"] = time.time()
        item["pinned"] = False
        self.items.insert(0, item)
        self._trim()
        if PERSIST_UNPINNED:
            self._changed()

    def _trim(self):
        unpinned = [it for it in self.items if not it["pinned"]]
        while len(unpinned) > MAX_ITEMS:
            victim = unpinned.pop()          # oldest un-pinned
            self.items.remove(victim)
            if victim["kind"] == "image":
                self._rm_files(victim["id"])

    def add_text(self, text):
        encoded = text.encode("utf-8", "replace")
        iid = hashlib.sha1(encoded).hexdigest()[:24]
        if not self._touch(iid):
            self._insert(text_item(iid, text, encoded))

    def add_png(self, data):
        iid = hashlib.sha1(data).hexdigest()[:24]
        if self._touch(iid):
            return True
        path = self.image_path(iid)
        try:
            _atomic_write(path, data)
            fmt, w, h = GdkPixbuf.Pixbuf.get_file_info(path)
            if fmt is None or w <= 0 or h <= 0:
                raise ValueError("not a readable image")
            if w * h > MAX_IMAGE_PIXELS:
                raise ValueError("image too large (%dx%d)" % (w, h))
        except Exception as e:               # noqa: BLE001 - never crash the daemon
            _log("image skipped: %s" % e)
            self._rm_files(iid)
            return False
        self._insert({"id": iid, "kind": "image", "w": w, "h": h})
        return True

    def thumbnail(self, item):
        iid = item["id"]
        try:
            return GdkPixbuf.Pixbuf.new_from_file(self.thumb_path(iid))
        except GLib.Error:
            pass
        w, h = item["w"], item["h"]
        if w <= 0 or h <= 0:
            _, w, h = GdkPixbuf.Pixbuf.get_file_info(self.image_path(iid))
        if w <= 0 or h <= 0:
            raise ValueError("missing image dimensions")
        scale = min(1.0, THUMB_W / float(w), THUMB_H / float(h))
        tw = max(1, int(w * scale))
        th = max(1, int(h * scale))
        pb = GdkPixbuf.Pixbuf.new_from_file_at_scale(self.image_path(iid), tw, th, True)
        try:
            pb.savev(self.thumb_path(iid), "png", [], [])
        except GLib.Error as e:
            _log("could not cache thumbnail: %s" % e)
        return pb

    def delete(self, iid):
        it = self.get(iid)
        if it is None:
            return
        self.items.remove(it)
        if it["kind"] == "image":
            self._rm_files(iid)
        if it["pinned"] or PERSIST_UNPINNED:
            self._changed()

    def toggle_pin(self, iid):
        it = self.get(iid)
        if it is None:
            return
        it["pinned"] = not it["pinned"]
        if not it["pinned"]:
            # An old pin should not be its own eviction victim in a full list.
            self.items.remove(it)
            it["ts"] = time.time()
            self.items.insert(0, it)
        self._trim()
        self._changed()

    def clear_unpinned(self):
        for it in [i for i in self.items if not i["pinned"]]:
            self.items.remove(it)
            if it["kind"] == "image":
                self._rm_files(it["id"])
        if PERSIST_UNPINNED:
            self._changed()


# =============================================================================
# Where to put the popup: text caret (AT-SPI) -> mouse pointer
# =============================================================================
def _scale_factor():
    try:
        return max(1, int(Gdk.Display.get_default().get_primary_monitor().get_scale_factor()))
    except Exception:                        # noqa: BLE001
        return 1


class Locator:
    def __init__(self):
        self._atspi = None                   # None = not tried, False = unavailable
        self.reason = ""                     # why the last caret lookup failed

    def anchor(self, target):
        """-> (x, y, w, h, how); how is 'caret', 'pointer' or 'center'."""
        self.reason = ""
        if POSITION_MODE == "caret":
            rect = self._caret(target)
            if rect:
                return rect + ("caret",)
            _log("caret not used: %s" % (self.reason or "unknown"))
        x, y = self._pointer()
        if POSITION_MODE == "center":
            return (x, y, 0, 0, "center")
        return (x, y, 0, 0, "pointer")

    @staticmethod
    def _pointer():
        try:
            seat = Gdk.Display.get_default().get_default_seat()
            _screen, x, y = seat.get_pointer().get_position()
            return x, y
        except Exception:                    # noqa: BLE001
            return 100, 100

    # ---- AT-SPI ----
    def _get_atspi(self):
        if self._atspi is None:
            try:
                gi.require_version("Atspi", "2.0")
                from gi.repository import Atspi
                Atspi.init()
                try:
                    Atspi.set_timeout(300, 300)   # never hang long on a stuck app
                except Exception:            # noqa: BLE001
                    pass
                self._atspi = Atspi
            except Exception as e:           # noqa: BLE001
                self._atspi = False
                self.reason = "AT-SPI unavailable (%s)" % e
        return self._atspi or None

    def _caret(self, target):
        A = self._get_atspi()
        if A is None:
            return None
        deadline = time.monotonic() + ATSPI_BUDGET_S
        try:
            rect = self._find_caret(A, deadline)
        except Exception as e:               # noqa: BLE001
            self.reason = "AT-SPI error: %s" % e
            return None
        if rect is None:
            if not self.reason:
                self.reason = ("no focused text widget visible over AT-SPI "
                               "(this app probably does not expose it)")
            return None
        sc = _scale_factor()
        x, y, w, h = [v / float(sc) for v in rect]
        if target and target.get("rect"):    # sanity check against stale a11y data
            wx, wy, ww, wh = target["rect"]
            m = 60
            if not (wx - m <= x <= wx + ww + m and wy - m <= y <= wy + wh + m):
                self.reason = "caret lies outside the active window (stale AT-SPI data)"
                return None
        return (x, y, w, h)

    @staticmethod
    def _clear(node):
        try:
            node.clear_cache()
        except Exception:                    # noqa: BLE001
            pass

    @staticmethod
    def _has(A, node, state):
        try:
            ss = node.get_state_set()
            return bool(ss is not None and ss.contains(state))
        except Exception:                    # noqa: BLE001
            return False

    def _find_caret(self, A, deadline):
        desktop = A.get_desktop(0)
        self._clear(desktop)
        own = os.getpid()
        for i in range(desktop.get_child_count()):
            if time.monotonic() > deadline:
                self.reason = "AT-SPI search timed out"
                return None
            try:
                app = desktop.get_child_at_index(i)
                if app is None:
                    continue
                try:
                    if app.get_process_id() == own:
                        continue
                except Exception:            # noqa: BLE001
                    pass
                for j in range(app.get_child_count()):
                    win = app.get_child_at_index(j)
                    if win is None or not self._has(A, win, A.StateType.ACTIVE):
                        continue
                    rect = self._search_focus(A, win, deadline)
                    if rect:
                        return rect
            except Exception:                # noqa: BLE001
                continue
        return None

    def _search_focus(self, A, root, deadline):
        stack = [root]
        visited = 0
        while stack:
            if time.monotonic() > deadline or visited > ATSPI_MAX_NODES:
                self.reason = "AT-SPI search budget exhausted"
                return None
            node = stack.pop()
            visited += 1
            try:
                if self._has(A, node, A.StateType.FOCUSED):
                    rect = self._caret_rect(A, node)
                    if rect:
                        return rect
                n = node.get_child_count()
                if n > ATSPI_MAX_CHILDREN:
                    continue
                for k in range(n - 1, -1, -1):
                    child = node.get_child_at_index(k)
                    if child is not None:
                        stack.append(child)
            except Exception:                # noqa: BLE001
                continue
        return None

    @staticmethod
    def _caret_rect(A, node):
        try:
            if node.get_text_iface() is None:
                return None
            off = A.Text.get_caret_offset(node)
        except Exception:                    # noqa: BLE001
            return None
        if off < 0:
            return None
        # At the very end of the text the extents of 'off' can be empty -> use the
        # previous character and take its right edge.
        for o, at_right_edge in ((off, False), (off - 1, True)):
            if o < 0:
                continue
            try:
                r = A.Text.get_character_extents(node, o, A.CoordType.SCREEN)
            except Exception:                # noqa: BLE001
                continue
            if r is None or (r.width == 0 and r.height == 0) or r.height < 0:
                continue
            x = r.x + (r.width if at_right_edge else 0)
            return (x, r.y, 1, max(r.height, 1))
        return None


# =============================================================================
# The popup window
# =============================================================================
CSS = b"""
#clipwin { border: 1px solid rgba(128,128,128,0.65); }
.clip-btn { padding: 0 6px; min-height: 22px; min-width: 22px; }
row.clip-pinned:not(:selected) { background-color: rgba(128,128,128,0.12); }
#clipwin row:not(:selected):hover { background-color: alpha(@theme_selected_bg_color,0.15); }
#clipwin row { border-bottom: 1px solid rgba(128,128,128,0.16); }
#clipwin row:selected { background-color: @theme_selected_bg_color; color: @theme_selected_fg_color; }
.clip-hint { font-size: 80%; opacity: 0.82; }
.clip-title { font-weight: bold; }
"""


def _install_css():
    prov = Gtk.CssProvider()
    try:
        prov.load_from_data(CSS)
        Gtk.StyleContext.add_provider_for_screen(
            Gdk.Screen.get_default(), prov, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
    except Exception as e:                   # noqa: BLE001
        _log("CSS not applied: %s" % e)


class Popup:
    def __init__(self, daemon):
        self.d = daemon
        self._anchor = None
        self._pos = None
        self._ids = []
        self._had_focus = False
        self._build()

    # ---- construction (done once) ----
    def _build(self):
        _install_css()
        win = Gtk.Window(type=Gtk.WindowType.TOPLEVEL)
        win.set_name("clipwin")
        win.set_title("Clipboard Manager")
        win.set_icon_name("clipmgr")
        win.set_decorated(False)
        win.set_resizable(False)
        win.set_skip_taskbar_hint(True)
        win.set_skip_pager_hint(True)
        win.set_keep_above(True)
        win.set_accept_focus(True)
        win.set_focus_on_map(True)
        win.stick()                           # always appear on the current workspace
        win.set_size_request(WIN_WIDTH, -1)
        win.connect("delete-event", self._on_delete_event)
        win.connect("key-press-event", self._on_key)
        win.connect("notify::is-active", self._on_active)

        outer = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=0)
        win.add(outer)

        header = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        header.set_margin_start(10)
        header.set_margin_end(6)
        header.set_margin_top(6)
        header.set_margin_bottom(4)
        title = Gtk.Label(label="Clipboard Manager")
        title.set_xalign(0)
        title.get_style_context().add_class("clip-title")
        header.pack_start(title, True, True, 0)
        self.login_button=Gtk.CheckButton.new_with_label("Start at login")
        self.login_button.set_tooltip_text("Watch the clipboard in the background when you sign in")
        self.login_changed=self.login_button.connect("toggled",self._login_toggled)
        header.pack_start(self.login_button,False,False,0)
        clear = Gtk.Button(label="Clear")
        clear.set_tooltip_text("Clear unpinned items and keep your pins")
        clear.set_relief(Gtk.ReliefStyle.NONE)
        clear.set_can_focus(False)
        clear.connect("clicked", self._on_clear)
        header.pack_end(clear, False, False, 0)
        outer.pack_start(header, False, False, 0)
        if self.d.store.warning:
            warning = Gtk.Label(label=self.d.store.warning, wrap=True, max_width_chars=38)
            outer.pack_start(warning, False, False, 4)

        sw = Gtk.ScrolledWindow()
        sw.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        lb = Gtk.ListBox()
        lb.set_selection_mode(Gtk.SelectionMode.SINGLE)
        lb.set_activate_on_single_click(True)
        lb.connect("row-activated", self._on_row_activated)
        sw.add(lb)
        outer.pack_start(sw, True, True, 0)

        hint = Gtk.Label(label="\u2191\u2193 select \u00b7 Enter paste \u00b7 "
                               "P pin \u00b7 Del delete \u00b7 Esc close")
        hint.get_style_context().add_class("clip-hint")
        hint.set_margin_top(3)
        hint.set_margin_bottom(5)
        outer.pack_start(hint, False, False, 0)

        self.win, self.outer, self.sw, self.lb = win, outer, sw, lb

    # ---- rows ----
    def _make_row(self, item):
        row = Gtk.ListBoxRow()
        if item["pinned"]:
            row.get_style_context().add_class("clip-pinned")
        box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        box.set_margin_start(6)
        box.set_margin_end(4)
        box.set_margin_top(4)
        box.set_margin_bottom(4)

        if item["kind"] == "text":
            content = Gtk.Label(label=item.get("preview") or make_preview(item["text"]))
            content.set_xalign(0)
            content.set_hexpand(True)
            content.set_line_wrap(True)
            content.set_line_wrap_mode(Pango.WrapMode.WORD_CHAR)
            content.set_ellipsize(Pango.EllipsizeMode.END)
            content.set_lines(PREVIEW_LINES)
            content.set_max_width_chars(40)
        else:
            content = self._image_widget(item)
        box.pack_start(content, True, True, 0)

        delete = Gtk.Button(label="\u2715")
        pin = Gtk.Button(label="\u2605" if item["pinned"] else "\u2606")
        for b in (pin, delete):
            b.set_relief(Gtk.ReliefStyle.NONE)
            b.set_can_focus(False)
            b.set_focus_on_click(False)
            b.set_valign(Gtk.Align.CENTER)
            b.get_style_context().add_class("clip-btn")
        pin.set_tooltip_text("Unpin" if item["pinned"] else "Pin across sessions")
        delete.set_tooltip_text("Remove from history")
        pin.connect("clicked", self._on_pin, item["id"])
        delete.connect("clicked", self._on_delete, item["id"])
        box.pack_end(delete, False, False, 0)
        box.pack_end(pin, False, False, 0)

        row.add(box)
        row.item_id = item["id"]
        row.pinned = item["pinned"]
        return row

    def _image_widget(self, item):
        col = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        try:
            pb = self.d.store.thumbnail(item)
            img = Gtk.Image.new_from_pixbuf(pb)
        except (GLib.Error, ValueError):
            img = Gtk.Label(label="(image)")
        img.set_halign(Gtk.Align.START)
        col.pack_start(img, False, False, 0)
        cap = Gtk.Label()
        cap.set_markup("<small>Image %d\u00d7%d</small>" % (item.get("w", 0), item.get("h", 0)))
        cap.set_xalign(0)
        col.pack_start(cap, False, False, 0)
        return col

    def _empty_row(self):
        row = Gtk.ListBoxRow()
        row.set_activatable(False)
        row.set_selectable(False)
        lbl = Gtk.Label(label="Nothing copied yet")
        lbl.set_margin_top(22)
        lbl.set_margin_bottom(22)
        row.add(lbl)
        return row

    def _clear_rows(self):
        for child in self.lb.get_children():
            self.lb.remove(child)
            child.destroy()

    def _rebuild(self, select=0):
        items = self.d.store.ordered()
        self._ids = [it["id"] for it in items]
        # Keep unchanged rows in place on pin/delete. A hidden popup still
        # releases its rows and thumbnails as soon as GTK goes idle.
        current = {it["id"]: it["pinned"] for it in items}
        rows = {}
        for row in self.lb.get_children():
            iid = getattr(row, "item_id", None)
            if iid in current and row.pinned == current[iid]:
                rows[iid] = row
            else:
                row.destroy()
        for index, item in enumerate(items):
            row = rows.get(item["id"])
            if row is None:
                self.lb.insert(self._make_row(item), index)
            elif row.get_index() != index:
                self.lb.remove(row)
                self.lb.insert(row, index)
        if not items:
            self.lb.add(self._empty_row())
        self.lb.show_all()
        try:
            _min, nat = self.lb.get_preferred_height_for_width(WIN_WIDTH - 20)
        except Exception:                    # noqa: BLE001
            nat = LIST_MAX_HEIGHT
        self.sw.set_size_request(-1, max(40, min(nat, LIST_MAX_HEIGHT)))
        if items:
            if isinstance(select, str):
                idx = self._ids.index(select) if select in self._ids else 0
            else:
                idx = max(0, min(int(select), len(items) - 1))
            row = self.lb.get_row_at_index(idx)
            if row is not None:
                self.lb.select_row(row)
                row.grab_focus()

    # ---- show / hide / placement ----
    def visible(self):
        return self.win.get_visible()

    def _sync_login(self):
        import configparser
        entry=configparser.ConfigParser(interpolation=None,strict=False)
        try:
            entry.read(_autostart_file(),encoding="utf-8")
            enabled=(entry.has_section("Desktop Entry") and
                     not entry.getboolean("Desktop Entry","Hidden",fallback=False) and
                     entry.getboolean("Desktop Entry","X-GNOME-Autostart-enabled",fallback=True))
        except (ValueError,OSError,configparser.Error):
            enabled=False
        with self.login_button.handler_block(self.login_changed):
            self.login_button.set_active(enabled)

    def _login_toggled(self,button):
        try:
            if button.get_active():
                _install_autostart()
            else:
                _remove_autostart()
        except OSError as exc:
            self._sync_login()
            button.set_tooltip_text("Could not change login startup: "+str(exc))

    def show(self, anchor, ts=0):
        self._sync_login()
        self._anchor = anchor
        self._had_focus = False
        self._rebuild(0)
        self.outer.show_all()
        W, H = self._estimate_size()
        self._pos = self._compute_pos(W, H)
        self.win.move(*self._pos)
        self.win.show()
        if ts:
            self.win.present_with_time(ts)
        else:
            self.win.present()
        GLib.timeout_add(50, self._settle)        # fix position once the real size is known
        GLib.timeout_add(250, self._ensure_focus)

    def hide(self):
        self._had_focus = False
        self.win.hide()
        GLib.idle_add(self._free_rows)             # drop thumbnails while hidden

    def _free_rows(self):
        if not self.win.get_visible():
            self._clear_rows()
        return False

    def _estimate_size(self):
        try:
            return WIN_WIDTH, self.win.get_preferred_height_for_width(WIN_WIDTH)[1]
        except Exception:                    # noqa: BLE001
            return WIN_WIDTH, 300

    def _compute_pos(self, W, H):
        ax, ay, aw, ah, how = self._anchor
        disp = Gdk.Display.get_default()
        mon = disp.get_monitor_at_point(int(ax), int(ay)) or disp.get_primary_monitor()
        wa = mon.get_workarea()
        if how == "center":
            x = wa.x + (wa.width - W) // 2
            y = wa.y + (wa.height - H) // 3
        else:
            gap = 4
            x = int(ax) + (6 if how == "pointer" else 0)
            y = int(ay + ah + gap)                       # below the caret/pointer
            if y + H > wa.y + wa.height:                 # no room -> above it
                above = int(ay - H - gap)
                y = above if above >= wa.y else wa.y + wa.height - H
        x = max(wa.x, min(x, wa.x + wa.width - W))
        y = max(wa.y, min(y, wa.y + wa.height - H))
        return x, y

    def _settle(self):
        if not self.win.get_visible() or self._anchor is None:
            return False
        try:
            W, H = self.win.get_size()
            if H < 40:
                W, H = self._estimate_size()
            pos = self._compute_pos(W, H)
            self._pos = pos
            if tuple(self.win.get_position()) != tuple(pos):
                self.win.move(*pos)
        except Exception as e:               # noqa: BLE001
            _log("reposition failed: %s" % e)
        return False

    def _ensure_focus(self):
        if self.win.get_visible() and not self.win.is_active():
            _log("popup not focused yet - asking again")
            self.win.present()
        return False

    # ---- events ----
    def _on_delete_event(self, *_a):
        self.hide()
        return True

    def _on_active(self, win, _pspec):
        if win.is_active():
            self._had_focus = True
        elif self._had_focus and win.get_visible():
            self.hide()                       # clicked somewhere else

    @staticmethod
    def _is_letter_p(ev):
        if ev.keyval in (Gdk.KEY_p, Gdk.KEY_P):
            return True
        try:                                  # works with Arabic/Kurdish layouts too
            km = Gdk.Keymap.get_for_display(Gdk.Display.get_default())
            ok, _keys, vals = km.get_entries_for_keycode(ev.hardware_keycode)
            return bool(ok and any(v in (Gdk.KEY_p, Gdk.KEY_P) for v in vals))
        except Exception:                    # noqa: BLE001
            return False

    def _on_key(self, _win, ev):
        if ev.keyval == Gdk.KEY_Escape:
            self.hide()
            return True
        if ev.state & Gtk.accelerator_get_default_mod_mask():
            return False                      # leave Ctrl/Alt/Shift combos alone
        if ev.keyval in (Gdk.KEY_Delete, Gdk.KEY_KP_Delete):
            self._act_on_selected("delete")
            return True
        if self._is_letter_p(ev):
            self._act_on_selected("pin")
            return True
        return False

    def _selected_id(self):
        row = self.lb.get_selected_row()
        if row is None:
            return None, 0
        idx = row.get_index()
        if 0 <= idx < len(self._ids):
            return self._ids[idx], idx
        return None, 0

    def _act_on_selected(self, action):
        iid, idx = self._selected_id()
        if iid is None:
            return
        if action == "delete":
            self.d.store.delete(iid)
            GLib.idle_add(self._refresh, idx)
        else:
            self.d.store.toggle_pin(iid)
            GLib.idle_add(self._refresh, iid)

    def _refresh(self, select):
        if self.win.get_visible():
            self._rebuild(select)
            GLib.timeout_add(30, self._settle)
        return False

    def _on_row_activated(self, _lb, row):
        idx = row.get_index()
        if 0 <= idx < len(self._ids):
            self.d.paste(self._ids[idx])

    def _on_pin(self, _btn, iid):
        self.d.store.toggle_pin(iid)
        GLib.idle_add(self._refresh, iid)     # deferred: we are inside the button's signal

    def _on_delete(self, _btn, iid):
        idx = self._ids.index(iid) if iid in self._ids else 0
        self.d.store.delete(iid)
        GLib.idle_add(self._refresh, idx)

    def _on_clear(self, _btn):
        self.d.store.clear_unpinned()
        GLib.idle_add(self._refresh, 0)


# =============================================================================
# The daemon: clipboard watcher + hotkey + IPC + paste
# =============================================================================
class Daemon:
    def __init__(self, sock):
        self._sock = sock
        self._chan = None
        self._kb = None
        self._gen = 0
        self._cap_src = 0
        self._own_xid = None
        self._paste_src = 0
        self._target = None
        self._xdotool = shutil.which("xdotool")
        self._xprop = shutil.which("xprop")
        self.store = Store()
        self.locator = Locator()
        self.popup = None
        self.clip = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
        self.clip.connect("owner-change", self._on_owner_change)
        if AUTO_PASTE and not self._xdotool:
            sys.stderr.write("clipmgr: xdotool not found - items will be copied but not "
                             "auto-pasted.  sudo apt install xdotool\n")

    # ---- lifecycle ----
    def run(self):
        self._setup_ipc()
        self._setup_hotkey()
        self._setup_signals()
        try:
            has_notify = Gdk.Display.get_default().supports_selection_notification()
        except Exception:                    # noqa: BLE001
            has_notify = True
        if not has_notify:
            _log("no XFixes selection notifications -> polling once per second")
            GLib.timeout_add_seconds(1, self._poll)
        self._schedule_capture()              # grab whatever is on the clipboard now
        _log("running (hotkey %s)" % HOTKEY)
        Gtk.main()
        self._cleanup()

    def _cleanup(self):
        self._cancel_paste()
        self.store.shutdown()
        try:
            self._sock.close()
            os.unlink(_sock_path())
        except OSError:
            pass

    def _poll(self):
        self._schedule_capture()
        return True

    def _setup_signals(self):
        for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            try:
                GLib.unix_signal_add(GLib.PRIORITY_HIGH, sig, self._on_signal, sig)
            except Exception:                # noqa: BLE001
                signal.signal(sig, signal.SIG_DFL)

    def _on_signal(self, _sig):
        Gtk.main_quit()
        return False

    # ---- IPC (--toggle / --quit) ----
    def _setup_ipc(self):
        self._chan = GLib.IOChannel.unix_new(self._sock.fileno())
        GLib.io_add_watch(self._chan, GLib.PRIORITY_DEFAULT, GLib.IOCondition.IN,
                          self._on_ipc)

    def _on_ipc(self, _chan, _cond):
        try:
            while True:
                data = self._sock.recv(256)
                self._handle_cmd(data.decode("ascii", "replace").strip())
        except (BlockingIOError, InterruptedError):
            pass
        except OSError as e:
            _log("ipc error: %s" % e)
        return True

    def _handle_cmd(self, cmd):
        _log("command: %s" % cmd)
        if cmd == "toggle":
            self.toggle()
        elif cmd == "show" and not (self.popup and self.popup.visible()):
            self.show_popup()
        elif cmd == "hide" and self.popup and self.popup.visible():
            self.popup.hide()
        elif cmd == "quit":
            Gtk.main_quit()

    # ---- hotkey ----
    def _setup_hotkey(self):
        try:
            gi.require_version("Keybinder", "3.0")
            from gi.repository import Keybinder
            Keybinder.init()
        except (ImportError, ValueError) as e:
            sys.stderr.write(
                "clipmgr: Keybinder not available (%s).\n"
                "  Install it:  sudo apt install gir1.2-keybinder-3.0\n"
                "  or bind this command to Super+V in Settings > Keyboard > Application "
                "Shortcuts:\n  python3 %s --toggle\n" % (e, os.path.abspath(__file__)))
            return
        self._kb = Keybinder
        if not Keybinder.bind(HOTKEY, self._on_hotkey, None):
            sys.stderr.write(
                "clipmgr: could not grab %s (already used by something else?).\n"
                "  Free that shortcut, or bind  python3 %s --toggle  in Settings > "
                "Keyboard > Application Shortcuts.\n" % (HOTKEY, os.path.abspath(__file__)))

    def _on_hotkey(self, *_args):
        ts = 0
        try:
            ts = self._kb.get_current_event_time()
        except Exception:                    # noqa: BLE001
            pass
        self.toggle(ts)

    # ---- popup ----
    def toggle(self, ts=0):
        if self.popup and self.popup.visible():
            self.popup.hide()
        else:
            self.show_popup(ts)

    def show_popup(self, ts=0):
        self._cancel_paste()
        self._target = self._probe_target()
        anchor = self.locator.anchor(self._target)
        _log("target=%s anchor=%s" % (self._target, anchor))
        if self.popup is None:
            self.popup = Popup(self)
        self.popup.show(anchor, ts)

    def _probe_target(self):
        """Remember which window had focus (for caret sanity-check and for pasting)."""
        t = {"xid": None, "rect": None, "cls": "", "terminal": False}
        try:
            w = Gdk.Screen.get_default().get_active_window()
            if w is not None:
                try:
                    t["xid"] = w.get_xid()
                except Exception:            # noqa: BLE001
                    pass
                try:
                    r = w.get_frame_extents()
                    t["rect"] = (r.x, r.y, r.width, r.height)
                except Exception:            # noqa: BLE001
                    pass
        except Exception:                    # noqa: BLE001
            pass
        if t["xid"] is None and self._xdotool:
            t["xid"] = self._xdotool_active()
        if AUTO_PASTE and self._xdotool and t["xid"] and self._xprop:
            try:
                out = subprocess.run(
                    [self._xprop, "-id", str(t["xid"]), "WM_CLASS"],
                    stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                    timeout=1, universal_newlines=True).stdout.lower()
                t["cls"] = out.strip()
                t["terminal"] = any(h in out for h in TERMINAL_HINTS)
            except Exception:                # noqa: BLE001
                pass
        return t

    def _xdotool_active(self):
        try:
            out = subprocess.run([self._xdotool, "getactivewindow"],
                                 stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                 timeout=1, universal_newlines=True).stdout.strip()
            return int(out) if out else None
        except Exception:                    # noqa: BLE001
            return None

    # ---- capturing ----
    def _on_owner_change(self, _clip, _event):
        self._schedule_capture()

    def _schedule_capture(self):
        self._gen += 1
        if self._cap_src:
            GLib.source_remove(self._cap_src)
        self._cap_src = GLib.timeout_add(CAPTURE_DELAY_MS, self._begin_capture)

    def _begin_capture(self):
        self._cap_src = 0
        if self._own_xid is not None:
            owner = Gdk.selection_owner_get(Gdk.SELECTION_CLIPBOARD)
            if hasattr(owner, "get_xid") and owner.get_xid() == self._own_xid:
                return False
        gen = self._gen
        self.clip.request_targets(lambda c, atoms, *a: self._on_targets(atoms, gen))
        return False

    def _on_targets(self, atoms, gen):
        if gen != self._gen:
            return
        names = set()
        for a in (atoms or []):
            try:
                names.add(a.name())
            except Exception:                # noqa: BLE001
                pass
        _log("clipboard targets: %s" % sorted(names))
        if SECRET_HINT in names:
            _log("marked secret by the source app - not recorded")
            return
        if names & TEXT_TARGETS:
            self.clip.request_text(lambda c, t, *a: self._on_text(t, gen))
        elif "image/png" in names:
            self.clip.request_contents(
                Gdk.Atom.intern("image/png", False),
                lambda c, sd, *a: self._on_png(sd, gen))
        elif any(n.startswith("image/") for n in names):
            self.clip.request_image(lambda c, pb, *a: self._on_pixbuf(pb, gen))

    def _on_text(self, text, gen):
        if gen != self._gen or not text:
            return
        if len(text) > MAX_TEXT_CHARS:
            _log("text too long (%d chars) - ignored" % len(text))
            return
        if not text.strip():
            return
        self.store.add_text(text)
        _log("recorded text (%d chars)" % len(text))

    def _on_png(self, sel, gen):
        if gen != self._gen:
            return
        data = None
        try:
            if sel is not None:
                data = sel.get_data()
        except Exception:                    # noqa: BLE001
            data = None
        if not data:                          # fall back to a decoded pixbuf
            self.clip.request_image(lambda c, pb, *a: self._on_pixbuf(pb, gen))
            return
        data = bytes(data)
        if len(data) > MAX_IMAGE_BYTES:
            _log("image too big (%d bytes) - ignored" % len(data))
            return
        if self.store.add_png(data):
            _log("recorded image (%d bytes)" % len(data))

    def _on_pixbuf(self, pb, gen):
        if gen != self._gen or pb is None:
            return
        if pb.get_width() * pb.get_height() > MAX_IMAGE_PIXELS:
            return
        ok, buf = pb.save_to_bufferv("png", [], [])
        if ok and len(buf) <= MAX_IMAGE_BYTES:
            if self.store.add_png(bytes(buf)):
                _log("recorded image (converted)")

    # ---- pasting ----
    def _set_clipboard(self, item):
        self._gen += 1
        try:
            if item["kind"] == "text":
                self.clip.set_text(text_content(item), -1)
            else:
                pb = GdkPixbuf.Pixbuf.new_from_file(self.store.image_path(item["id"]))
                self.clip.set_image(pb)
            owner = Gdk.selection_owner_get(Gdk.SELECTION_CLIPBOARD)
            self._own_xid = owner.get_xid() if hasattr(owner, "get_xid") else None
        except Exception as e:               # noqa: BLE001
            _log("could not set clipboard: %s" % e)
            return False
        return True

    def paste(self, iid):
        item = self.store.get(iid)
        if item is None:
            return
        self._cancel_paste()
        ok = self._set_clipboard(item)
        self.popup.hide()
        target = self._target or {}
        if ok and AUTO_PASTE and self._xdotool and target.get("xid") and self._own_xid:
            combo = "ctrl+shift+v" if target.get("terminal") else "ctrl+v"
            self._paste_src = GLib.timeout_add(PASTE_DELAY_MS, self._paste_step, target["xid"], combo)

    def _cancel_paste(self):
        if self._paste_src:
            GLib.source_remove(self._paste_src)
            self._paste_src = 0

    def _active_xid(self):
        try:
            w = Gdk.Screen.get_default().get_active_window()
            return w.get_xid() if w is not None else None
        except Exception:                    # noqa: BLE001
            return None

    def _paste_step(self, target_xid, combo):
        self._paste_src = 0
        # The user can change focus or copy again between selection and paste.
        # Never force-activate a previous window. Manual paste still works.
        active = self._active_xid() or self._xdotool_active()
        if active != target_xid:
            return False
        owner = Gdk.selection_owner_get(Gdk.SELECTION_CLIPBOARD)
        if hasattr(owner, "get_xid") and owner.get_xid() == self._own_xid:
            self._send_keys(combo)
        return False

    def _send_keys(self, combo):
        try:
            subprocess.run([self._xdotool, "key", "--clearmodifiers", combo],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                           timeout=3)
            _log("sent %s" % combo)
        except Exception as e:               # noqa: BLE001
            _log("xdotool failed: %s" % e)
        return False


# =============================================================================
# --check and main
# =============================================================================
def run_check():
    def line(ok, name, extra=""):
        print("  [%s] %-28s %s" % ("ok" if ok else "--", name, extra))

    print("clipmgr self-check")
    print("  python %s, GTK %d.%d.%d" % (
        sys.version.split()[0], Gtk.get_major_version(),
        Gtk.get_minor_version(), Gtk.get_micro_version()))
    disp = Gdk.Display.get_default()
    if disp is None:
        print("  [!!] no display - run this inside your XFCE session")
        return 1
    gtype = disp.__gtype__.name
    line(gtype == "GdkX11Display", "X11 session", gtype if gtype == "GdkX11Display"
         else gtype + " (clipmgr needs X11)")
    try:
        line(disp.supports_selection_notification(), "clipboard change events",
             "(otherwise it falls back to 1 s polling)")
    except Exception:                        # noqa: BLE001
        line(False, "clipboard change events")
    try:
        gi.require_version("Keybinder", "3.0")
        from gi.repository import Keybinder  # noqa: F401
        line(True, "Keybinder (Super+V grab)")
    except (ImportError, ValueError):
        line(False, "Keybinder (Super+V grab)",
             "sudo apt install gir1.2-keybinder-3.0   (or use --toggle shortcut)")
    try:
        gi.require_version("Atspi", "2.0")
        from gi.repository import Atspi
        Atspi.init()
        n = Atspi.get_desktop(0).get_child_count()
        line(True, "AT-SPI (caret position)", "%d accessible apps right now" % n)
    except Exception as e:                   # noqa: BLE001
        line(False, "AT-SPI (caret position)",
             "sudo apt install gir1.2-atspi-2.0  (%s) - popup will use the mouse" % e)
    line(bool(shutil.which("xdotool")), "xdotool (auto paste)",
         "" if shutil.which("xdotool") else "sudo apt install xdotool")
    line(bool(shutil.which("xprop")), "xprop (terminal detection)",
         "" if shutil.which("xprop") else "sudo apt install x11-utils")
    print("  data dir : %s" % _data_dir())
    print("  socket   : %s" % _sock_path())
    return 0


def main(args):
    GLib.set_application_name("Clipboard Manager")
    if args.check:
        return run_check()
    if Gdk.Display.get_default() is None:
        sys.stderr.write("clipmgr: no display found. Run it inside your desktop session.\n")
        return 1
    sock = acquire_socket()
    if sock is None:
        print("clipmgr is already running (use --toggle to show/hide the popup).")
        return 0
    if Gdk.Display.get_default().__gtype__.name != "GdkX11Display":
        sys.stderr.write("clipmgr: warning - this is not an X11 session; the global hotkey "
                         "and auto-paste will not work.\n")
    daemon=Daemon(sock)
    if args.show:
        GLib.idle_add(daemon.show_popup)
    daemon.run()
    return 0


if __name__ == "__main__":
    sys.exit(main(_ARGS))
