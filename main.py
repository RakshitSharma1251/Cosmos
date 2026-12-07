import sys
import os
import json
import time
import html as htmllib
import subprocess
import threading
import urllib.request
from datetime import datetime
from string import Template

try:
    import keyring  # passwords are stored in the macOS Keychain
except Exception:
    keyring = None

from PyQt6.QtWidgets import (
    QApplication, QMainWindow, QLineEdit, QPushButton, QTabWidget,
    QWidget, QVBoxLayout, QHBoxLayout, QDialog, QListWidget,
    QListWidgetItem, QLabel, QProgressBar, QMenu, QMessageBox, QCheckBox,
    QCompleter
)
from PyQt6.QtWebEngineWidgets import QWebEngineView
from PyQt6.QtWebEngineCore import (
    QWebEnginePage, QWebEngineProfile, QWebEngineDownloadRequest,
    QWebEngineUrlRequestInterceptor, QWebEngineScript
)
from PyQt6.QtCore import (
    QUrl, Qt, QTimer, QStandardPaths, pyqtSignal, QMarginsF, QStringListModel
)
from PyQt6.QtGui import (
    QShortcut, QKeySequence, QDesktopServices, QIcon, QPageLayout, QPageSize
)


BASE_DIR = os.path.dirname(os.path.abspath(__file__))
BOOKMARKS_FILE = os.path.join(BASE_DIR, "bookmarks.json")
HISTORY_FILE = os.path.join(BASE_DIR, "history.json")
SEARCHES_FILE = os.path.join(BASE_DIR, "searches.json")
PASSWORDS_FILE = os.path.join(BASE_DIR, "passwords.json")
SETTINGS_FILE = os.path.join(BASE_DIR, "settings.json")
PERMISSIONS_FILE = os.path.join(BASE_DIR, "permissions.json")
BLOCKLIST_FILE = os.path.join(BASE_DIR, "blocklist.txt")
HOME_FILE = os.path.join(BASE_DIR, "home.html")
LOGO_FILE = os.path.join(BASE_DIR, "logo.png")
SESSION_FILE = os.path.join(BASE_DIR, "session.json")
ZOOM_FILE = os.path.join(BASE_DIR, "zoom.json")

KEYCHAIN_SERVICE = "Cosmos"
PW_PREFIX = "__COSMOS_PW__"


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as file:
            return json.load(file)
    except (FileNotFoundError, json.JSONDecodeError):
        return default


def save_json(path, data):
    with open(path, "w", encoding="utf-8") as file:
        json.dump(data, file, indent=2)


def unique_name(folder, name):
    base, ext = os.path.splitext(name)
    candidate = name
    n = 1
    while os.path.exists(os.path.join(folder, candidate)):
        candidate = base + " (" + str(n) + ")" + ext
        n += 1
    return candidate


def to_mb(size):
    return "{:.1f} MB".format(size / 1048576)


def downloads_folder():
    return QStandardPaths.writableLocation(
        QStandardPaths.StandardLocation.DownloadLocation
    )


def safe_filename(text):
    keep = "".join(c for c in text if c.isalnum() or c in " -_")
    return keep.strip()[:60] or "page"


def site_key(host):
    host = (host or "").lower()
    return host[4:] if host.startswith("www.") else host


# Finds the main article text on a page (used by reader mode)
READER_JS = r"""
(function () {
  var groups = new Map();
  document.querySelectorAll('p').forEach(function (p) {
    var t = p.innerText.trim();
    if (t.length < 40) return;
    var k = p.parentElement;
    groups.set(k, (groups.get(k) || 0) + t.length);
  });
  var best = null, bestScore = 0;
  groups.forEach(function (v, k) { if (v > bestScore) { bestScore = v; best = k; } });
  if (!best) return JSON.stringify({ok: false});
  var items = [];
  best.querySelectorAll('h1,h2,h3,p,blockquote,li,pre').forEach(function (e) {
    var t = e.innerText.trim();
    var tag = e.tagName.toLowerCase();
    if (!t || (tag === 'li' && t.length < 25)) return;
    items.push([tag, t]);
  });
  var h1 = document.querySelector('h1');
  return JSON.stringify({ok: true, title: h1 ? h1.innerText : document.title, items: items});
})()
"""


# Watches login forms and reports the username + password to Cosmos
# (it only reports when you actually submit a form with a password in it)
PASSWORD_CAPTURE_JS = r"""
(function () {
  if (window.__cosmosPw) return;
  window.__cosmosPw = true;
  var last = '';

  function shown(el) {
    var r = el.getBoundingClientRect();
    return r.width > 0 && r.height > 0;
  }

  function grab(root) {
    var all = [].slice.call((root || document).querySelectorAll('input[type=password]'));
    var pws = all.filter(function (e) { return e.value && shown(e); });
    if (!pws.length) return;

    var fresh = pws.filter(function (e) { return e.autocomplete === 'new-password'; });
    var pw = fresh[0] || pws[0];
    var scope = pw.form || document;

    var user = '';
    [].slice.call(scope.querySelectorAll('input')).forEach(function (e) {
      var t = (e.type || 'text').toLowerCase();
      if ((t === 'text' || t === 'email' || t === 'tel') && e.value &&
          (e.compareDocumentPosition(pw) & Node.DOCUMENT_POSITION_FOLLOWING)) {
        user = e.value;
      }
    });

    var msg = JSON.stringify({user: user, pass: pw.value, host: location.hostname});
    if (msg === last) return;
    last = msg;
    console.log('__COSMOS_PW__' + msg);
  }

  document.addEventListener('submit', function (e) { grab(e.target); }, true);
  document.addEventListener('click', function (e) {
    var b = e.target.closest && e.target.closest('button,input[type=submit],[role=button]');
    if (b) grab();
  }, true);
  document.addEventListener('keydown', function (e) {
    if (e.key === 'Enter') grab();
  }, true);
})();
"""

HAS_PASSWORD_JS = "!!document.querySelector('input[type=password]')"

# Fills a saved login into the page (works with React / Vue style forms too)
FILL_JS = r"""
(function (u, p, force) {
  function setv(el, v) {
    var d = Object.getOwnPropertyDescriptor(HTMLInputElement.prototype, 'value');
    d.set.call(el, v);
    el.dispatchEvent(new Event('input', {bubbles: true}));
    el.dispatchEvent(new Event('change', {bubbles: true}));
  }
  var pws = [].slice.call(document.querySelectorAll('input[type=password]')).filter(function (e) {
    var r = e.getBoundingClientRect();
    return r.width > 0 && r.height > 0;
  });
  if (!pws.length) return false;
  var pw = pws[0];
  if (pw.value && !force) return false;
  var scope = pw.form || document;
  var cands = [].slice.call(scope.querySelectorAll('input')).filter(function (e) {
    var t = (e.type || 'text').toLowerCase();
    return (t === 'text' || t === 'email' || t === 'tel') &&
           (e.compareDocumentPosition(pw) & Node.DOCUMENT_POSITION_FOLLOWING);
  });
  var uf = cands.length ? cands[cands.length - 1] : null;
  if (uf && u && (!uf.value || force)) setv(uf, u);
  setv(pw, p);
  return true;
})(__USER__, __PASS__, __FORCE__)
"""


def fill_js(user, password, force):
    return (
        FILL_JS
        .replace("__USER__", json.dumps(user))
        .replace("__PASS__", json.dumps(password))
        .replace("__FORCE__", "true" if force else "false")
    )


# =============================
# Themes (buttons are bevelled so they look raised)
# =============================

THEMES = {
    "Dusk": {
        "bg": "#0e1020", "panel": "#171a33", "text": "#e9e7f5",
        "accent": "#6f7cff", "on": "#ffffff", "border": "#2b3059",
        "input": "#0b0d1b", "hi": "#2a2f5c", "lo": "#1a1d3b", "edge": "#07081a",
    },
    "Daylight": {
        "bg": "#e4e8f0", "panel": "#f6f8fc", "text": "#1a2038",
        "accent": "#4c5bd4", "on": "#ffffff", "border": "#b8c0d6",
        "input": "#ffffff", "hi": "#ffffff", "lo": "#d5dbea", "edge": "#98a2c2",
    },
    "Brass": {
        "bg": "#17120d", "panel": "#241c13", "text": "#f2e6d0",
        "accent": "#d9a441", "on": "#1a1208", "border": "#4a3a24",
        "input": "#120e09", "hi": "#3a2d1b", "lo": "#261d11", "edge": "#0a0705",
    },
}

PRIVATE_THEME = {
    "bg": "#0a0a0a", "panel": "#1a1a1a", "text": "#f3f4f6",
    "accent": "#e5484d", "on": "#ffffff", "border": "#333333",
    "input": "#121212", "hi": "#2c2c2c", "lo": "#181818", "edge": "#000000",
}

STYLESHEET = Template("""
QMainWindow, QDialog, QWidget { background: $bg; color: $text; }
QToolBar { background: $panel; border: none; padding: 5px; spacing: 5px; }
QPushButton {
    background: qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 $hi, stop:1 $lo);
    color: $text;
    border: 1px solid $border;
    border-bottom: 3px solid $edge;
    border-radius: 7px;
    padding: 5px 10px;
}
QPushButton:hover {
    background: qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 $accent, stop:1 $lo);
    color: $on;
}
QPushButton:pressed {
    background: $lo;
    border-bottom: 1px solid $edge;
    padding-top: 7px;
}
QPushButton:disabled { color: $border; }
QLineEdit {
    background: $input; color: $text;
    border: 1px solid $border; border-top: 2px solid $edge;
    border-radius: 8px; padding: 6px 10px;
}
QLineEdit:focus { border: 1px solid $accent; border-top: 2px solid $accent; }
QTabWidget::pane { border: none; }
QTabBar::tab {
    background: qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 $hi, stop:1 $lo);
    color: $text; padding: 7px 14px; margin-right: 2px;
    border: 1px solid $border; border-bottom: none;
    border-top-left-radius: 8px; border-top-right-radius: 8px;
}
QTabBar::tab:selected { background: $accent; color: $on; }
QListWidget { background: $input; border: 1px solid $border; }
QListWidget::item:selected { background: $accent; color: $on; }
QAbstractItemView {
    background: $input; color: $text; border: 1px solid $border;
    selection-background-color: $accent; selection-color: $on;
}
QProgressBar {
    background: $input; border: 1px solid $border;
    border-radius: 4px; text-align: center;
}
QProgressBar::chunk { background: $accent; }
QStatusBar { background: $panel; }
QMenu { background: $panel; border: 1px solid $border; padding: 4px; }
QMenu::item { padding: 6px 18px; }
QMenu::item:selected { background: $accent; color: $on; }
""")


# =============================
# Ad and tracker blocker
# =============================

DEFAULT_BLOCKED = """
doubleclick.net googlesyndication.com googleadservices.com
google-analytics.com googletagservices.com adservice.google.com
scorecardresearch.com quantserve.com hotjar.com adnxs.com taboola.com
outbrain.com criteo.com criteo.net rubiconproject.com pubmatic.com
openx.net amazon-adsystem.com moatads.com adsrvr.org mixpanel.com
ads-twitter.com analytics.tiktok.com bat.bing.com clarity.ms krxd.net
demdex.net casalemedia.com
""".split()


class AdBlocker(QWebEngineUrlRequestInterceptor):

    list_ready = pyqtSignal(int)

    def __init__(self):
        super().__init__()

        self.enabled = True
        self.count = 0
        self.domains = set(DEFAULT_BLOCKED)
        self.load_extra_list()

    def load_extra_list(self):
        # Optional blocklist.txt: one domain per line (hosts-file lines work too)
        try:
            with open(BLOCKLIST_FILE, "r", encoding="utf-8") as file:
                for line in file:
                    line = line.split("#")[0].strip()
                    if line:
                        domain = line.split()[-1].lower()
                        if "." in domain and domain != "0.0.0.0":
                            self.domains.add(domain)
        except FileNotFoundError:
            pass

    def download_list(self):
        # Downloads a big public blocklist in the background
        def work():
            try:
                url = "https://raw.githubusercontent.com/StevenBlack/hosts/master/hosts"
                data = urllib.request.urlopen(url, timeout=30).read()
                with open(BLOCKLIST_FILE, "wb") as file:
                    file.write(data)
                self.load_extra_list()
                self.list_ready.emit(len(self.domains))
            except Exception:
                self.list_ready.emit(0)

        threading.Thread(target=work, daemon=True).start()

    def is_blocked(self, host):
        parts = host.lower().split(".")
        for i in range(len(parts) - 1):
            if ".".join(parts[i:]) in self.domains:
                return True
        return False

    def interceptRequest(self, info):
        if not self.enabled:
            return

        host = info.requestUrl().host()

        # Never block the site you are actually visiting
        if host == info.firstPartyUrl().host():
            return

        if self.is_blocked(host):
            info.block(True)
            self.count += 1


COSMETIC_JS = r"""
(function () {
  var css = [
    'ins.adsbygoogle', '[id^="google_ads"]', '[id*="div-gpt-ad"]',
    'iframe[src*="doubleclick"]', 'iframe[src*="googlesyndication"]',
    '.ad-banner', '.ad-container', '.ad-slot', '.advert', '.advertisement',
    '#masthead-ad', 'ytd-ad-slot-renderer', 'ytd-display-ad-renderer',
    'ytd-promoted-sparkles-web-renderer', '#player-ads', '.video-ads',
    '.ytp-ad-module', 'ytd-banner-promo-renderer'
  ].join(',') + '{display:none !important}';
  var style = document.createElement('style');
  style.textContent = css;
  (document.head || document.documentElement).appendChild(style);

  if (location.hostname.indexOf('youtube.com') > -1) {
    setInterval(function () {
      var player = document.querySelector('.html5-video-player.ad-showing video');
      if (player) {
        player.muted = true;
        if (isFinite(player.duration)) player.currentTime = player.duration;
      }
      var skip = document.querySelector(
        '.ytp-skip-ad-button, .ytp-ad-skip-button, .ytp-ad-skip-button-modern');
      if (skip) skip.click();
      var close = document.querySelector('.ytp-ad-overlay-close-button');
      if (close) close.click();
    }, 300);
  }
})();
"""


ADBLOCK = AdBlocker()


# =============================
# Saved passwords (the passwords live in the macOS Keychain;
# passwords.json only lists which site + username pairs exist)
# =============================

class PasswordStore:

    def __init__(self):
        self.entries = load_json(PASSWORDS_FILE, [])

    def available(self):
        return keyring is not None

    def for_site(self, site):
        return [e for e in self.entries if e["site"] == site]

    def exists(self, site, user):
        return any(e["site"] == site and e["user"] == user for e in self.entries)

    def get(self, site, user):
        if not self.available():
            return None
        try:
            return keyring.get_password(KEYCHAIN_SERVICE, site + "|" + user)
        except Exception:
            return None

    def save(self, site, user, password):
        if not self.available():
            return False
        try:
            keyring.set_password(KEYCHAIN_SERVICE, site + "|" + user, password)
        except Exception:
            return False

        if not self.exists(site, user):
            self.entries.append({"site": site, "user": user})
            save_json(PASSWORDS_FILE, self.entries)

        return True

    def delete(self, site, user):
        if self.available():
            try:
                keyring.delete_password(KEYCHAIN_SERVICE, site + "|" + user)
            except Exception:
                pass

        self.entries = [
            e for e in self.entries
            if not (e["site"] == site and e["user"] == user)
        ]
        save_json(PASSWORDS_FILE, self.entries)

    def clear(self):
        for entry in list(self.entries):
            self.delete(entry["site"], entry["user"])


PASSWORDS = PasswordStore()


class CosmosPage(QWebEnginePage):
    # Receives the login details sent by PASSWORD_CAPTURE_JS

    password_seen = pyqtSignal(str)

    def javaScriptConsoleMessage(self, level, message, line, source):
        if message.startswith(PW_PREFIX):
            self.password_seen.emit(message[len(PW_PREFIX):])
            return

        super().javaScriptConsoleMessage(level, message, line, source)


class AddressBar(QLineEdit):
    # Shows your recent searches when you click into an empty address bar

    def show_recent(self):
        completer = self.completer()

        if completer and not self.text():
            completer.setCompletionPrefix("")
            completer.complete()

    def focusInEvent(self, event):
        super().focusInEvent(event)
        QTimer.singleShot(0, self.show_recent)

    def mousePressEvent(self, event):
        super().mousePressEvent(event)
        self.show_recent()


# =============================
# Bookmarks / History / Search history window
# =============================

class ListDialog(QDialog):

    def __init__(self, parent, title, entries, save_path, open_callback):
        super().__init__(parent)

        self.setWindowTitle(title)
        self.resize(700, 500)

        self.entries = entries
        self.save_path = save_path
        self.open_callback = open_callback

        layout = QVBoxLayout(self)

        self.search = QLineEdit()
        self.search.setPlaceholderText("Search...")
        self.search.textChanged.connect(self.refresh)
        layout.addWidget(self.search)

        self.list_widget = QListWidget()
        self.list_widget.itemDoubleClicked.connect(self.open_item)
        layout.addWidget(self.list_widget)

        buttons = QHBoxLayout()

        remove_button = QPushButton("Remove selected")
        remove_button.clicked.connect(self.remove_selected)
        buttons.addWidget(remove_button)

        clear_button = QPushButton("Clear all")
        clear_button.clicked.connect(self.clear_all)
        buttons.addWidget(clear_button)

        layout.addLayout(buttons)

        self.refresh()

    def refresh(self):
        self.list_widget.clear()
        query = self.search.text().strip().lower()

        for entry in reversed(self.entries):
            text = entry["title"] + "  —  " + entry["url"]

            if "time" in entry:
                text = entry["time"] + "   " + text

            if query and query not in text.lower():
                continue

            item = QListWidgetItem(text)
            item.setData(Qt.ItemDataRole.UserRole, entry)
            self.list_widget.addItem(item)

    def open_item(self, item):
        entry = item.data(Qt.ItemDataRole.UserRole)
        self.open_callback(entry["url"])
        self.accept()

    def remove_selected(self):
        for item in self.list_widget.selectedItems():
            entry = item.data(Qt.ItemDataRole.UserRole)
            if entry in self.entries:
                self.entries.remove(entry)

        save_json(self.save_path, self.entries)
        self.refresh()

    def clear_all(self):
        self.entries.clear()
        save_json(self.save_path, self.entries)
        self.refresh()


# =============================
# Saved passwords window
# =============================

class PasswordsDialog(QDialog):

    def __init__(self, parent, on_reset_never):
        super().__init__(parent)

        self.setWindowTitle("Saved passwords")
        self.resize(650, 450)

        self.on_reset_never = on_reset_never

        layout = QVBoxLayout(self)

        if not PASSWORDS.available():
            warning = QLabel(
                "Password saving is off. Install it with:  pip install keyring"
            )
            layout.addWidget(warning)

        self.search = QLineEdit()
        self.search.setPlaceholderText("Search sites or usernames...")
        self.search.textChanged.connect(self.refresh)
        layout.addWidget(self.search)

        self.list_widget = QListWidget()
        layout.addWidget(self.list_widget)

        buttons = QHBoxLayout()

        show_button = QPushButton("Show password")
        show_button.clicked.connect(self.show_password)
        buttons.addWidget(show_button)

        copy_button = QPushButton("Copy password")
        copy_button.clicked.connect(self.copy_password)
        buttons.addWidget(copy_button)

        delete_button = QPushButton("Delete")
        delete_button.clicked.connect(self.delete_selected)
        buttons.addWidget(delete_button)

        layout.addLayout(buttons)

        more = QHBoxLayout()

        never_button = QPushButton("Reset \"Never save\" sites")
        never_button.clicked.connect(self.reset_never)
        more.addWidget(never_button)

        clear_button = QPushButton("Delete all")
        clear_button.clicked.connect(self.delete_all)
        more.addWidget(clear_button)

        layout.addLayout(more)

        self.refresh()

    def refresh(self):
        self.list_widget.clear()
        query = self.search.text().strip().lower()

        for entry in PASSWORDS.entries:
            text = entry["site"] + "   —   " + (entry["user"] or "(no username)")

            if query and query not in text.lower():
                continue

            item = QListWidgetItem(text)
            item.setData(Qt.ItemDataRole.UserRole, entry)
            self.list_widget.addItem(item)

    def selected_entry(self):
        item = self.list_widget.currentItem()
        return item.data(Qt.ItemDataRole.UserRole) if item else None

    def show_password(self):
        entry = self.selected_entry()

        if not entry:
            return

        password = PASSWORDS.get(entry["site"], entry["user"])

        if password is None:
            QMessageBox.warning(self, "Saved passwords", "Couldn't read this password from the Keychain.")
            return

        QMessageBox.information(
            self, "Password for " + entry["site"],
            "Username: " + entry["user"] + "\nPassword: " + password
        )

    def copy_password(self):
        entry = self.selected_entry()

        if not entry:
            return

        password = PASSWORDS.get(entry["site"], entry["user"])

        if password is None:
            return

        clipboard = QApplication.clipboard()
        clipboard.setText(password)

        # Wipe it from the clipboard after 30 seconds
        QTimer.singleShot(
            30000,
            lambda: clipboard.clear() if clipboard.text() == password else None
        )

        QMessageBox.information(
            self, "Saved passwords", "Copied. It will be cleared from the clipboard in 30 seconds."
        )

    def delete_selected(self):
        entry = self.selected_entry()

        if entry:
            PASSWORDS.delete(entry["site"], entry["user"])
            self.refresh()

    def delete_all(self):
        answer = QMessageBox.question(
            self, "Delete all", "Delete every saved password?"
        )

        if answer == QMessageBox.StandardButton.Yes:
            PASSWORDS.clear()
            self.refresh()

    def reset_never(self):
        self.on_reset_never()
        QMessageBox.information(
            self, "Saved passwords", "Cosmos will ask about those sites again."
        )


# =============================
# Downloads window
# =============================

class DownloadsDialog(QDialog):

    def __init__(self, parent, records):
        super().__init__(parent)

        self.setWindowTitle("Downloads")
        self.resize(650, 450)
        self.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)

        self.records = records
        self.rows = {}

        layout = QVBoxLayout(self)

        self.empty_label = QLabel("No downloads yet")
        layout.addWidget(self.empty_label)

        self.list_widget = QListWidget()
        layout.addWidget(self.list_widget)

        clear_button = QPushButton("Clear finished")
        clear_button.clicked.connect(self.clear_finished)
        layout.addWidget(clear_button)

        self.timer = QTimer(self)
        self.timer.timeout.connect(self.refresh)
        self.timer.start(300)

        self.refresh()

    def refresh(self):
        self.empty_label.setVisible(len(self.records) == 0)

        for record in self.records:
            if id(record) not in self.rows:
                self.add_row(record)
            self.update_row(record)

    def add_row(self, record):
        widget = QWidget()
        row_layout = QVBoxLayout(widget)

        top = QHBoxLayout()

        name_label = QLabel(record["name"])
        top.addWidget(name_label, 1)

        show_button = QPushButton("Show in folder")
        show_button.clicked.connect(
            lambda checked=False, record=record: self.show_file(record)
        )
        top.addWidget(show_button)

        cancel_button = QPushButton("Cancel")
        cancel_button.clicked.connect(
            lambda checked=False, record=record: self.cancel(record)
        )
        top.addWidget(cancel_button)

        row_layout.addLayout(top)

        bar = QProgressBar()
        row_layout.addWidget(bar)

        status = QLabel("")
        row_layout.addWidget(status)

        item = QListWidgetItem()
        item.setSizeHint(widget.sizeHint())
        self.list_widget.addItem(item)
        self.list_widget.setItemWidget(item, widget)

        self.rows[id(record)] = {
            "item": item, "bar": bar, "status": status,
            "show": show_button, "cancel": cancel_button
        }

    def update_row(self, record):
        row = self.rows[id(record)]
        bar = row["bar"]
        status = row["status"]

        state = record["state"]
        received = record["received"]
        total = record["total"]

        row["show"].setEnabled(state == "done")
        row["cancel"].setEnabled(state == "active")

        if state == "done":
            bar.setRange(0, 100)
            bar.setValue(100)
            status.setText("Completed — " + record["path"])
        elif state == "cancelled":
            bar.setRange(0, 100)
            bar.setValue(0)
            status.setText("Cancelled")
        elif state == "failed":
            bar.setRange(0, 100)
            bar.setValue(0)
            status.setText("Failed")
        else:
            if total > 0:
                bar.setRange(0, 100)
                bar.setValue(int(received * 100 / total))
                status.setText(to_mb(received) + " / " + to_mb(total))
            else:
                bar.setRange(0, 0)
                status.setText("Downloading... " + to_mb(received))

    def show_file(self, record):
        path = record["path"]

        if sys.platform == "darwin" and os.path.exists(path):
            subprocess.run(["open", "-R", path])
        else:
            QDesktopServices.openUrl(
                QUrl.fromLocalFile(os.path.dirname(path))
            )

    def cancel(self, record):
        try:
            record["request"].cancel()
        except RuntimeError:
            pass

    def clear_finished(self):
        for record in list(self.records):
            if record["state"] == "active":
                continue

            self.records.remove(record)
            row = self.rows.pop(id(record), None)

            if row:
                index = self.list_widget.row(row["item"])
                self.list_widget.takeItem(index)

        self.refresh()


# =============================
# Main browser window
# =============================

class Cosmos(QMainWindow):

    windows = []

    def __init__(self, private=False):
        super().__init__()

        self.private = private
        self.downloads = []
        self.closed_tabs = []
        self.arranging = False
        self.pw_prompt_open = False
        self.last_pw = None
        self.warned_keyring = False

        self.resize(1200, 800)

        if os.path.exists(LOGO_FILE):
            self.setWindowIcon(QIcon(LOGO_FILE))

        self.bookmarks = load_json(BOOKMARKS_FILE, [])
        self.history = [] if private else load_json(HISTORY_FILE, [])
        self.searches = [] if private else load_json(SEARCHES_FILE, [])
        self.permissions = load_json(PERMISSIONS_FILE, {})
        self.zoom = {} if private else load_json(ZOOM_FILE, {})

        settings = load_json(SETTINGS_FILE, {})
        self.theme_name = settings.get("theme", "Dusk")
        self.never_save = settings.get("never_save", [])
        ADBLOCK.enabled = settings.get("adblock", True)

        if self.theme_name not in THEMES:
            self.theme_name = "Dusk"

        # Profile (private = separate, temporary storage)
        if private:
            self.setWindowTitle("Cosmos — Private")
            self.profile = QWebEngineProfile()
            self.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)
            self.destroyed.connect(self.profile.deleteLater)
        else:
            self.setWindowTitle("Cosmos")
            self.profile = QWebEngineProfile.defaultProfile()

        self.profile.setUrlRequestInterceptor(ADBLOCK)
        ADBLOCK.list_ready.connect(self.on_list_ready)
        self.apply_cosmetic()
        self.apply_password_script()
        self.profile.downloadRequested.connect(self.handle_download)

        # Tabs
        self.tabs = QTabWidget()
        self.tabs.setTabsClosable(True)
        self.tabs.tabCloseRequested.connect(self.close_tab)
        self.tabs.currentChanged.connect(self.tab_changed)
        self.tabs.setMovable(True)
        self.tabs.tabBar().tabMoved.connect(self.fix_pin_order)
        self.tabs.tabBar().setContextMenuPolicy(
            Qt.ContextMenuPolicy.CustomContextMenu
        )
        self.tabs.tabBar().customContextMenuRequested.connect(self.tab_menu)

        # Find bar
        self.find_bar = QWidget()
        find_layout = QHBoxLayout(self.find_bar)
        find_layout.setContentsMargins(6, 4, 6, 4)

        self.find_input = QLineEdit()
        self.find_input.setPlaceholderText("Find in page...")
        self.find_input.textChanged.connect(self.find_next)
        self.find_input.returnPressed.connect(self.find_next)
        find_layout.addWidget(self.find_input)

        find_prev_button = QPushButton("↑")
        find_prev_button.clicked.connect(self.find_previous)
        find_layout.addWidget(find_prev_button)

        find_next_button = QPushButton("↓")
        find_next_button.clicked.connect(self.find_next)
        find_layout.addWidget(find_next_button)

        find_close_button = QPushButton("✕")
        find_close_button.clicked.connect(self.hide_find)
        find_layout.addWidget(find_close_button)

        self.find_bar.hide()

        central = QWidget()
        central_layout = QVBoxLayout(central)
        central_layout.setContentsMargins(0, 0, 0, 0)
        central_layout.setSpacing(0)
        central_layout.addWidget(self.tabs)
        central_layout.addWidget(self.find_bar)
        self.setCentralWidget(central)

        # Toolbar
        toolbar = self.addToolBar("Navigation")
        toolbar.setMovable(False)

        if private:
            toolbar.addWidget(QLabel("🕵️ Private"))

        self.add_button(toolbar, "←", self.go_back)
        self.add_button(toolbar, "→", self.go_forward)
        self.add_button(toolbar, "⟳", self.reload_page)
        self.add_button(toolbar, "⌂", self.go_home)

        self.address_bar = AddressBar()
        self.address_bar.setPlaceholderText(
            "Search or enter website address..."
        )
        self.address_bar.returnPressed.connect(self.navigate)
        toolbar.addWidget(self.address_bar)

        # Recent searches dropdown
        self.search_model = QStringListModel()
        self.completer = QCompleter(self.search_model, self)
        self.completer.setCaseSensitivity(Qt.CaseSensitivity.CaseInsensitive)
        self.completer.setFilterMode(Qt.MatchFlag.MatchContains)
        self.completer.setMaxVisibleItems(8)
        self.completer.activated.connect(self.on_suggestion)
        self.address_bar.setCompleter(self.completer)
        self.refresh_suggestions()

        self.shield_button = self.add_button(
            toolbar, "🛡 0", self.show_shield_menu
        )
        self.add_button(toolbar, "🔑", self.show_password_menu)
        self.tools_button = self.add_button(toolbar, "⋯", self.show_tools_menu)
        self.add_button(toolbar, "★", self.add_bookmark)
        self.add_button(toolbar, "🔖", self.show_bookmarks)
        self.add_button(toolbar, "🕘", self.show_history)
        self.add_button(toolbar, "📥", self.show_downloads)
        self.add_button(toolbar, "🌙", self.cycle_theme)
        self.add_button(toolbar, "🕵️", self.open_private_window)
        self.add_button(toolbar, "+", self.new_tab_and_focus)

        # Keyboard shortcuts (Ctrl means ⌘ on Mac)
        self.add_shortcut("Ctrl+T", self.new_tab_and_focus)
        self.add_shortcut("Ctrl+W", self.close_current_tab)
        self.add_shortcut("Ctrl+L", self.focus_address_bar)
        self.add_shortcut("Ctrl+R", self.reload_page)
        self.add_shortcut("Ctrl+F", self.show_find)
        self.add_shortcut("Ctrl+D", self.add_bookmark)
        self.add_shortcut("Ctrl+Y", self.show_history)
        self.add_shortcut("Ctrl+Shift+B", self.show_bookmarks)
        self.add_shortcut("Ctrl+Shift+J", self.show_downloads)
        self.add_shortcut("Ctrl+Shift+N", self.open_private_window)
        self.add_shortcut("Ctrl+Shift+M", self.cycle_theme)
        self.add_shortcut("Ctrl+Shift+A", self.toggle_adblock)
        self.add_shortcut("Ctrl+Shift+T", self.reopen_closed_tab)
        self.add_shortcut("Ctrl+Shift+P", self.toggle_pin)
        self.add_shortcut("Ctrl++", lambda: self.change_zoom(0.1))
        self.add_shortcut("Ctrl+=", lambda: self.change_zoom(0.1))
        self.add_shortcut("Ctrl+-", lambda: self.change_zoom(-0.1))
        self.add_shortcut("Ctrl+0", lambda: self.change_zoom(0))
        self.add_shortcut("Ctrl+P", self.print_pdf)
        self.add_shortcut("Ctrl+Shift+S", self.take_screenshot)
        self.add_shortcut("Ctrl+Shift+R", self.toggle_reader)
        self.add_shortcut("Ctrl+Shift+K", self.manage_passwords)
        self.add_shortcut("Ctrl+Shift+H", self.show_search_history)
        self.add_shortcut("Esc", self.hide_find)

        # Keep the shield counter and the home page stats up to date
        self.stats_timer = QTimer(self)
        self.stats_timer.timeout.connect(self.update_stats)
        self.stats_timer.start(1000)

        self.apply_theme()
        self.restore_session()

    # -------------------------
    # Small helpers
    # -------------------------

    def add_button(self, toolbar, text, function):
        button = QPushButton(text)
        button.clicked.connect(function)
        toolbar.addWidget(button)
        return button

    def add_shortcut(self, keys, function):
        shortcut = QShortcut(QKeySequence(keys), self)
        shortcut.activated.connect(function)

    # -------------------------
    # Themes
    # -------------------------

    def apply_theme(self):
        if self.private:
            colors = PRIVATE_THEME
        else:
            colors = THEMES[self.theme_name]

        self.setStyleSheet(STYLESHEET.substitute(colors))

    def cycle_theme(self):
        if self.private:
            self.statusBar().showMessage(
                "Private windows use their own theme", 2000
            )
            return

        names = list(THEMES)
        index = names.index(self.theme_name)
        self.theme_name = names[(index + 1) % len(names)]

        self.apply_theme()
        self.save_settings()

        self.statusBar().showMessage("Theme: " + self.theme_name, 2000)

    def save_settings(self):
        save_json(SETTINGS_FILE, {
            "theme": self.theme_name,
            "adblock": ADBLOCK.enabled,
            "never_save": self.never_save
        })

    # -------------------------
    # Shield: ad / tracker blocking
    # -------------------------

    def apply_cosmetic(self):
        scripts = self.profile.scripts()

        for script in scripts.find("cosmos-cosmetic"):
            scripts.remove(script)

        if ADBLOCK.enabled:
            script = QWebEngineScript()
            script.setName("cosmos-cosmetic")
            script.setSourceCode(COSMETIC_JS)
            script.setInjectionPoint(
                QWebEngineScript.InjectionPoint.DocumentReady
            )
            script.setWorldId(QWebEngineScript.ScriptWorldId.MainWorld)
            script.setRunsOnSubFrames(False)
            scripts.insert(script)

    def update_blocklist(self):
        self.statusBar().showMessage("Downloading blocklist...", 3000)
        ADBLOCK.download_list()

    def on_list_ready(self, count):
        if count:
            self.statusBar().showMessage(
                "Blocklist ready: " + str(count) + " domains", 4000
            )
        else:
            self.statusBar().showMessage(
                "Couldn't download the blocklist (check your internet)", 4000
            )

    def toggle_adblock(self):
        ADBLOCK.enabled = not ADBLOCK.enabled
        self.apply_cosmetic()
        self.save_settings()
        self.update_stats()

        state = "on" if ADBLOCK.enabled else "off"
        self.statusBar().showMessage("Ad and tracker blocking " + state, 2500)

    def show_shield_menu(self):
        menu = QMenu(self)

        info = menu.addAction(
            str(ADBLOCK.count) + " blocked this session"
        )
        info.setEnabled(False)

        menu.addSeparator()

        label = "Turn blocking off" if ADBLOCK.enabled else "Turn blocking on"
        menu.addAction(label, self.toggle_adblock)

        menu.addAction("Update blocklist", self.update_blocklist)
        menu.addAction("Manage saved site permissions", self.manage_permissions)

        menu.exec(
            self.shield_button.mapToGlobal(
                self.shield_button.rect().bottomLeft()
            )
        )

    def update_stats(self):
        icon = "🛡" if ADBLOCK.enabled else "⚪"
        self.shield_button.setText(icon + " " + str(ADBLOCK.count))

        # Show the count on the home page plaque
        browser = self.current_browser()

        if browser and self.is_home(browser.url()):
            browser.page().runJavaScript(
                "if (window.setStats) setStats(" + str(ADBLOCK.count) + ");"
            )

    # -------------------------
    # Site permissions (camera, microphone, location, ...)
    # -------------------------

    def attach_permissions(self, page):
        if hasattr(page, "permissionRequested"):
            # Newer PyQt6 (Qt 6.8+)
            page.permissionRequested.connect(self.on_permission)
        else:
            page.featurePermissionRequested.connect(
                lambda url, feature, page=page:
                self.on_feature_permission(page, url, feature)
            )

    def on_permission(self, permission):
        origin = permission.origin().toString()
        name = permission.permissionType().name

        if self.ask_permission(origin, name):
            permission.grant()
        else:
            permission.deny()

    def on_feature_permission(self, page, url, feature):
        origin = url.toString()
        name = feature.name

        policy = QWebEnginePage.PermissionPolicy

        if self.ask_permission(origin, name):
            page.setFeaturePermission(url, feature, policy.PermissionGrantedByUser)
        else:
            page.setFeaturePermission(url, feature, policy.PermissionDeniedByUser)

    def ask_permission(self, origin, name):
        key = origin + " | " + name

        if key in self.permissions:
            return self.permissions[key]

        box = QMessageBox(self)
        box.setWindowTitle("Site permission")
        box.setText(origin + "\nwants to use: " + name)

        allow_button = box.addButton("Allow", QMessageBox.ButtonRole.AcceptRole)
        box.addButton("Block", QMessageBox.ButtonRole.RejectRole)

        remember = QCheckBox("Remember my choice for this site")

        if not self.private:
            box.setCheckBox(remember)

        box.exec()

        allowed = box.clickedButton() == allow_button

        if remember.isChecked() and not self.private:
            self.permissions[key] = allowed
            save_json(PERMISSIONS_FILE, self.permissions)

        return allowed

    def manage_permissions(self):
        dialog = QDialog(self)
        dialog.setWindowTitle("Saved site permissions")
        dialog.resize(600, 400)

        layout = QVBoxLayout(dialog)

        list_widget = QListWidget()
        layout.addWidget(list_widget)

        def refresh():
            list_widget.clear()
            for key, allowed in self.permissions.items():
                text = ("Allowed   " if allowed else "Blocked   ") + key
                item = QListWidgetItem(text)
                item.setData(Qt.ItemDataRole.UserRole, key)
                list_widget.addItem(item)

        def remove_selected():
            for item in list_widget.selectedItems():
                self.permissions.pop(item.data(Qt.ItemDataRole.UserRole), None)
            save_json(PERMISSIONS_FILE, self.permissions)
            refresh()

        def clear_all():
            self.permissions.clear()
            save_json(PERMISSIONS_FILE, self.permissions)
            refresh()

        buttons = QHBoxLayout()

        remove_button = QPushButton("Forget selected")
        remove_button.clicked.connect(remove_selected)
        buttons.addWidget(remove_button)

        clear_button = QPushButton("Forget all")
        clear_button.clicked.connect(clear_all)
        buttons.addWidget(clear_button)

        layout.addLayout(buttons)

        refresh()
        dialog.exec()

    # -------------------------
    # Saved passwords
    # -------------------------

    def apply_password_script(self):
        scripts = self.profile.scripts()

        for script in scripts.find("cosmos-passwords"):
            scripts.remove(script)

        script = QWebEngineScript()
        script.setName("cosmos-passwords")
        script.setSourceCode(PASSWORD_CAPTURE_JS)
        script.setInjectionPoint(QWebEngineScript.InjectionPoint.DocumentReady)
        script.setWorldId(QWebEngineScript.ScriptWorldId.MainWorld)
        script.setRunsOnSubFrames(False)
        scripts.insert(script)

    def on_password_seen(self, browser, data):
        # Called when you submit a login form
        if self.private or self.pw_prompt_open:
            return

        if not PASSWORDS.available():
            if not self.warned_keyring:
                self.warned_keyring = True
                self.statusBar().showMessage(
                    "To save passwords, run:  pip install keyring", 6000
                )
            return

        try:
            info = json.loads(data)
        except ValueError:
            return

        site = site_key(info.get("host"))
        user = info.get("user", "")
        password = info.get("pass", "")

        if not site or not password or site in self.never_save:
            return

        # Ignore the same login seen twice in a few seconds
        now = time.time()
        signature = (site, user, password)

        if self.last_pw and self.last_pw[0] == signature and now - self.last_pw[1] < 10:
            return

        self.last_pw = (signature, now)

        existing = None

        if PASSWORDS.exists(site, user):
            existing = PASSWORDS.get(site, user)

            if existing == password:
                return

        update = existing is not None

        QTimer.singleShot(
            0, lambda: self.ask_save_password(site, user, password, update)
        )

    def ask_save_password(self, site, user, password, update):
        self.pw_prompt_open = True

        box = QMessageBox(self)
        box.setWindowTitle("Save password?")
        box.setText(
            ("Update the saved password for " if update else "Save the password for ")
            + (user or "(no username)") + "\non " + site + "?"
        )

        save_button = box.addButton(
            "Update" if update else "Save", QMessageBox.ButtonRole.AcceptRole
        )
        box.addButton("Not now", QMessageBox.ButtonRole.RejectRole)
        never_button = box.addButton(
            "Never for this site", QMessageBox.ButtonRole.DestructiveRole
        )

        box.exec()

        clicked = box.clickedButton()
        self.pw_prompt_open = False

        if clicked == save_button:
            if PASSWORDS.save(site, user, password):
                self.statusBar().showMessage("Password saved to Keychain 🔑", 3000)
            else:
                self.statusBar().showMessage("Couldn't save to the Keychain", 4000)

        elif clicked == never_button:
            if site not in self.never_save:
                self.never_save.append(site)
                self.save_settings()

    def autofill(self, browser):
        # Fills the saved login when a page has a password box
        if self.in_reader(browser):
            return

        site = site_key(browser.url().host())
        accounts = PASSWORDS.for_site(site) if site else []

        if not accounts or not PASSWORDS.available():
            return

        def after_check(has_password):
            if not has_password:
                return

            entry = accounts[-1]
            password = PASSWORDS.get(site, entry["user"])

            if password is not None:
                browser.page().runJavaScript(
                    fill_js(entry["user"], password, False)
                )

        browser.page().runJavaScript(HAS_PASSWORD_JS, after_check)

    def on_page_loaded(self, browser):
        self.autofill(browser)

        # Some sites draw the login box a moment after loading
        QTimer.singleShot(1500, lambda: self.safe_autofill(browser))

    def safe_autofill(self, browser):
        try:
            if self.tabs.indexOf(browser) >= 0:
                self.autofill(browser)
        except RuntimeError:
            pass

    def show_password_menu(self):
        menu = QMenu(self)

        browser = self.current_browser()
        site = site_key(browser.url().host()) if browser else ""
        accounts = PASSWORDS.for_site(site) if site else []

        if not PASSWORDS.available():
            note = menu.addAction("Install keyring to save passwords")
            note.setEnabled(False)
            menu.addSeparator()

        for entry in accounts:
            menu.addAction(
                "Fill: " + (entry["user"] or "(no username)"),
                lambda entry=entry: self.fill_account(entry)
            )

        if accounts:
            menu.addSeparator()

        menu.addAction("Manage saved passwords", self.manage_passwords)

        button = self.sender()
        menu.exec(button.mapToGlobal(button.rect().bottomLeft()))

    def fill_account(self, entry):
        browser = self.current_browser()

        if not browser:
            return

        password = PASSWORDS.get(entry["site"], entry["user"])

        if password is None:
            self.statusBar().showMessage("Couldn't read the Keychain", 3000)
            return

        browser.page().runJavaScript(fill_js(entry["user"], password, True))

    def reset_never_save(self):
        self.never_save.clear()
        self.save_settings()

    def manage_passwords(self):
        dialog = PasswordsDialog(self, self.reset_never_save)
        dialog.exec()

    # -------------------------
    # Search history
    # -------------------------

    def record_search(self, text, url):
        if self.private:
            return

        self.searches = [e for e in self.searches if e["title"].lower() != text.lower()]

        self.searches.append({
            "title": text,
            "url": url,
            "time": datetime.now().strftime("%Y-%m-%d %H:%M")
        })

        if len(self.searches) > 200:
            del self.searches[0:len(self.searches) - 200]

        save_json(SEARCHES_FILE, self.searches)
        self.refresh_suggestions()

    def refresh_suggestions(self):
        # Newest searches first
        self.search_model.setStringList(
            [entry["title"] for entry in reversed(self.searches)]
        )

    def on_suggestion(self, text):
        self.address_bar.setText(text)
        self.navigate()

    def show_search_history(self):
        if self.private:
            self.statusBar().showMessage(
                "Searches aren't saved in private mode", 2000
            )
            return

        dialog = ListDialog(
            self, "Search history", self.searches,
            SEARCHES_FILE, self.open_url_in_current_tab
        )
        dialog.exec()
        self.refresh_suggestions()

    # -------------------------
    # Private window
    # -------------------------

    def open_private_window(self):
        window = Cosmos(private=True)
        Cosmos.windows.append(window)
        window.show()

    # -------------------------
    # Home page
    # -------------------------

    def home_url(self):
        return QUrl.fromLocalFile(HOME_FILE)

    def is_home(self, url):
        return (
            url.isLocalFile()
            and os.path.abspath(url.toLocalFile()) == HOME_FILE
        )

    def display_url(self, url):
        if self.is_home(url):
            return ""
        return url.toString()

    # -------------------------
    # Tabs
    # -------------------------

    def make_browser(self):
        browser = QWebEngineView()

        page = CosmosPage(self.profile, browser)
        browser.setPage(page)

        self.attach_permissions(page)
        page.pdfPrintingFinished.connect(self.on_pdf_done)
        page.password_seen.connect(
            lambda data, browser=browser: self.on_password_seen(browser, data)
        )

        return browser

    def new_tab(self, url=None, pinned=False):
        browser = self.make_browser()
        browser.setProperty("pinned", False)
        browser.setUrl(QUrl(url) if url else self.home_url())

        index = self.tabs.addTab(browser, "New Tab")
        self.tabs.setCurrentIndex(index)

        browser.titleChanged.connect(
            lambda title, browser=browser:
            self.update_tab_title(browser, title)
        )
        browser.urlChanged.connect(
            lambda url, browser=browser:
            self.update_address_bar(browser, url)
        )
        browser.loadFinished.connect(
            lambda ok, browser=browser:
            self.record_history(browser, ok)
        )
        browser.loadFinished.connect(
            lambda ok: self.update_stats()
        )
        browser.loadFinished.connect(
            lambda ok, browser=browser:
            self.on_page_loaded(browser) if ok else None
        )
        browser.urlChanged.connect(
            lambda url, browser=browser: self.apply_zoom(browser)
        )
        browser.loadFinished.connect(
            lambda ok, browser=browser: self.apply_zoom(browser)
        )

        if pinned:
            self.set_pinned(browser, True)

        return browser

    def new_tab_and_focus(self):
        self.new_tab()
        self.address_bar.clear()
        self.focus_address_bar()

    def close_tab(self, index):
        if self.tabs.count() == 1:
            return

        widget = self.tabs.widget(index)

        if widget.property("pinned"):
            self.statusBar().showMessage("Unpin this tab to close it", 2500)
            return

        # Remember it so it can be reopened
        url = widget.url().toString()

        if not self.private and url and not self.is_home(widget.url()):
            self.closed_tabs.append(url)
            del self.closed_tabs[:-20]

        self.tabs.removeTab(index)
        widget.deleteLater()

    def close_current_tab(self):
        self.close_tab(self.tabs.currentIndex())

    def reopen_closed_tab(self):
        if not self.closed_tabs:
            self.statusBar().showMessage("No closed tabs to reopen", 2000)
            return

        self.new_tab(self.closed_tabs.pop())

    # -------------------------
    # Pinned tabs
    # -------------------------

    def set_pinned(self, browser, value):
        browser.setProperty("pinned", value)
        self.update_tab_title(browser, browser.title())
        self.fix_pin_order()

    def toggle_pin(self):
        browser = self.current_browser()

        if browser:
            self.set_pinned(browser, not browser.property("pinned"))

    def fix_pin_order(self, *args):
        # Pinned tabs always stay together on the left
        if self.arranging:
            return

        self.arranging = True
        bar = self.tabs.tabBar()
        target = 0

        for i in range(self.tabs.count()):
            if self.tabs.widget(i).property("pinned"):
                if i != target:
                    bar.moveTab(i, target)
                target += 1

        self.arranging = False

    def tab_menu(self, pos):
        index = self.tabs.tabBar().tabAt(pos)

        if index < 0:
            return

        browser = self.tabs.widget(index)
        pinned = bool(browser.property("pinned"))

        menu = QMenu(self)
        menu.addAction(
            "Unpin tab" if pinned else "Pin tab",
            lambda: self.set_pinned(browser, not pinned)
        )
        menu.addAction(
            "Close tab",
            lambda: self.close_tab(self.tabs.indexOf(browser))
        )
        menu.addAction("Reopen closed tab", self.reopen_closed_tab)
        menu.exec(self.tabs.tabBar().mapToGlobal(pos))

    # -------------------------
    # Session restore
    # -------------------------

    def restore_session(self):
        data = {} if self.private else load_json(SESSION_FILE, {})
        saved = data.get("tabs", []) if isinstance(data, dict) else []

        if not saved:
            self.new_tab()
            return

        for entry in saved:
            self.new_tab(entry.get("url") or None, entry.get("pinned", False))

        current = data.get("current", 0)

        if 0 <= current < self.tabs.count():
            self.tabs.setCurrentIndex(current)

    def closeEvent(self, event):
        if not self.private:
            saved = []

            for i in range(self.tabs.count()):
                browser = self.tabs.widget(i)
                url = browser.url().toString()

                if self.is_home(browser.url()):
                    url = ""

                saved.append({
                    "url": url,
                    "pinned": bool(browser.property("pinned"))
                })

            save_json(SESSION_FILE, {
                "tabs": saved,
                "current": self.tabs.currentIndex()
            })

        super().closeEvent(event)

    def tab_changed(self, index):
        if index < 0:
            return

        browser = self.tabs.widget(index)

        if browser:
            self.address_bar.setText(self.display_url(browser.url()))

    def update_tab_title(self, browser, title):
        index = self.tabs.indexOf(browser)

        if index >= 0:
            if title and not self.is_home(browser.url()):
                text = title[:20]
            else:
                text = "New Tab"

            if browser.property("pinned"):
                text = "📌 " + text[:8]

            self.tabs.setTabText(index, text)

    # -------------------------
    # Navigation
    # -------------------------

    def current_browser(self):
        return self.tabs.currentWidget()

    def go_back(self):
        browser = self.current_browser()
        if browser:
            browser.back()

    def go_forward(self):
        browser = self.current_browser()
        if browser:
            browser.forward()

    def reload_page(self):
        browser = self.current_browser()
        if browser:
            browser.reload()

    def go_home(self):
        browser = self.current_browser()
        if browser:
            browser.setUrl(self.home_url())

    def focus_address_bar(self):
        self.address_bar.setFocus()
        self.address_bar.selectAll()

    def navigate(self):
        text = self.address_bar.text().strip()

        if not text:
            return

        if text.startswith(("http://", "https://", "file://")):
            url = text
        elif "." in text and " " not in text:
            url = "https://" + text
        else:
            query = QUrl.toPercentEncoding(text).data().decode()
            url = "https://www.google.com/search?q=" + query
            self.record_search(text, url)

        browser = self.current_browser()

        if browser:
            browser.setUrl(QUrl(url))

    def open_url_in_current_tab(self, url):
        browser = self.current_browser()

        if browser:
            browser.setUrl(QUrl(url))

    def update_address_bar(self, browser, url):
        if browser == self.current_browser():
            self.address_bar.setText(self.display_url(url))

    # -------------------------
    # Find in page
    # -------------------------

    def show_find(self):
        self.find_bar.show()
        self.find_input.setFocus()
        self.find_input.selectAll()

    def hide_find(self):
        if not self.find_bar.isVisible():
            return

        self.find_bar.hide()

        for i in range(self.tabs.count()):
            self.tabs.widget(i).findText("")

    def find_next(self):
        browser = self.current_browser()

        if browser:
            browser.findText(self.find_input.text())

    def find_previous(self):
        browser = self.current_browser()

        if browser:
            browser.findText(
                self.find_input.text(),
                QWebEnginePage.FindFlag.FindBackward
            )

    # -------------------------
    # Page tools: zoom, PDF, screenshot, reader mode
    # -------------------------

    def show_tools_menu(self):
        menu = QMenu(self)
        menu.addAction("Zoom in", lambda: self.change_zoom(0.1))
        menu.addAction("Zoom out", lambda: self.change_zoom(-0.1))
        menu.addAction("Reset zoom", lambda: self.change_zoom(0))
        menu.addSeparator()
        menu.addAction("Reader mode", self.toggle_reader)
        menu.addAction("Save page as PDF", self.print_pdf)
        menu.addAction("Take screenshot", self.take_screenshot)
        menu.addSeparator()
        menu.addAction("Search history", self.show_search_history)
        menu.addAction("Saved passwords", self.manage_passwords)
        menu.exec(
            self.tools_button.mapToGlobal(self.tools_button.rect().bottomLeft())
        )

    def apply_zoom(self, browser):
        host = browser.url().host()
        browser.setZoomFactor(self.zoom.get(host, 1.0) if host else 1.0)

    def change_zoom(self, step):
        browser = self.current_browser()

        if not browser:
            return

        host = browser.url().host()

        if not host:
            self.statusBar().showMessage("Zoom isn't available on this page", 2000)
            return

        if step == 0:
            factor = 1.0
        else:
            factor = round(min(5.0, max(0.25, browser.zoomFactor() + step)), 2)

        browser.setZoomFactor(factor)

        if factor == 1.0:
            self.zoom.pop(host, None)
        else:
            self.zoom[host] = factor

        if not self.private:
            save_json(ZOOM_FILE, self.zoom)

        self.statusBar().showMessage(
            host + ": " + str(int(round(factor * 100))) + "%", 2000
        )

    def print_pdf(self):
        browser = self.current_browser()

        if not browser:
            return

        folder = downloads_folder()
        name = unique_name(folder, safe_filename(browser.title()) + ".pdf")

        layout = QPageLayout(
            QPageSize(QPageSize.PageSizeId.A4),
            QPageLayout.Orientation.Portrait,
            QMarginsF(15, 15, 15, 15),
            QPageLayout.Unit.Millimeter
        )

        browser.page().printToPdf(os.path.join(folder, name), layout)
        self.statusBar().showMessage("Saving PDF...", 3000)

    def on_pdf_done(self, path, ok):
        if ok:
            self.statusBar().showMessage(
                "Saved to Downloads: " + os.path.basename(path), 4000
            )
        else:
            self.statusBar().showMessage("Couldn't save the PDF", 4000)

    def take_screenshot(self):
        browser = self.current_browser()

        if not browser:
            return

        folder = downloads_folder()
        stamp = datetime.now().strftime("%Y-%m-%d %H.%M.%S")
        name = unique_name(folder, "Cosmos screenshot " + stamp + ".png")

        if browser.grab().save(os.path.join(folder, name), "PNG"):
            self.statusBar().showMessage("Saved to Downloads: " + name, 4000)
        else:
            self.statusBar().showMessage("Couldn't save the screenshot", 4000)

    def in_reader(self, browser):
        original = browser.property("reader_url")
        return bool(original) and original == browser.url().toString()

    def toggle_reader(self):
        browser = self.current_browser()

        if not browser:
            return

        if self.in_reader(browser):
            original = browser.property("reader_url")
            browser.setProperty("reader_url", "")
            browser.setUrl(QUrl(original))
            return

        if not browser.url().host():
            self.statusBar().showMessage(
                "Reader mode works on web pages only", 2000
            )
            return

        browser.page().runJavaScript(
            READER_JS,
            lambda result, browser=browser: self.show_reader(browser, result)
        )

    def show_reader(self, browser, result):
        try:
            data = json.loads(result)
        except (TypeError, ValueError):
            data = {}

        if not data.get("ok") or len(data.get("items", [])) < 3:
            self.statusBar().showMessage(
                "Reader mode can't find an article on this page", 3000
            )
            return

        url = browser.url()
        browser.setProperty("reader_url", url.toString())
        browser.setHtml(self.reader_html(data), url)

    def reader_html(self, data):
        colors = PRIVATE_THEME if self.private else THEMES[self.theme_name]
        esc = htmllib.escape

        body = []

        for tag, text in data["items"]:
            if tag == "h1" and text == data["title"]:
                continue
            if tag == "li":
                body.append("<p class='li'>• " + esc(text) + "</p>")
            else:
                body.append("<" + tag + ">" + esc(text) + "</" + tag + ">")

        return (
            "<!DOCTYPE html><html><head><meta charset='utf-8'><style>"
            "body{margin:0;background:" + colors["bg"] + ";color:" + colors["text"] + ";"
            "font-family:Georgia,'Times New Roman',serif;}"
            "main{max-width:680px;margin:0 auto;padding:48px 24px 96px;"
            "font-size:19px;line-height:1.75}"
            "h1{font-size:36px;line-height:1.2;margin:0 0 8px}"
            "h2,h3{line-height:1.3;margin-top:1.8em}"
            "p{margin:0 0 1.1em}p.li{margin-left:1em}"
            "blockquote{margin:1.2em 0;padding-left:1em;"
            "border-left:3px solid " + colors["accent"] + ";opacity:.85}"
            "pre{overflow:auto;padding:12px;background:" + colors["input"] + "}"
            ".note{font:13px system-ui,sans-serif;opacity:.6;margin-bottom:32px}"
            "</style></head><body><main>"
            "<h1>" + esc(data["title"]) + "</h1>"
            "<div class='note'>Reader mode. Press Cmd+Shift+R to go back.</div>"
            + "".join(body) +
            "</main></body></html>"
        )

    # -------------------------
    # Bookmarks
    # -------------------------

    def add_bookmark(self):
        if self.private:
            self.statusBar().showMessage(
                "Bookmarks are disabled in private mode", 2000
            )
            return

        browser = self.current_browser()

        if not browser:
            return

        url = browser.url().toString()

        if url.startswith("file://") or url == "about:blank":
            self.statusBar().showMessage("Can't bookmark this page", 2000)
            return

        for bookmark in self.bookmarks:
            if bookmark["url"] == url:
                self.statusBar().showMessage("Already bookmarked", 2000)
                return

        self.bookmarks.append({
            "title": browser.title() or url,
            "url": url
        })

        save_json(BOOKMARKS_FILE, self.bookmarks)
        self.statusBar().showMessage("Bookmarked ★", 2000)

    def show_bookmarks(self):
        dialog = ListDialog(
            self, "Bookmarks", self.bookmarks,
            BOOKMARKS_FILE, self.open_url_in_current_tab
        )
        dialog.exec()

    # -------------------------
    # History
    # -------------------------

    def record_history(self, browser, ok):
        if self.private or not ok or self.in_reader(browser):
            return

        url = browser.url().toString()

        if url.startswith("file://") or url == "about:blank":
            return

        self.history.append({
            "title": browser.title() or url,
            "url": url,
            "time": datetime.now().strftime("%Y-%m-%d %H:%M")
        })

        if len(self.history) > 1000:
            del self.history[0:len(self.history) - 1000]

        save_json(HISTORY_FILE, self.history)

    def show_history(self):
        if self.private:
            self.statusBar().showMessage(
                "History isn't recorded in private mode", 2000
            )
            return

        dialog = ListDialog(
            self, "History", self.history,
            HISTORY_FILE, self.open_url_in_current_tab
        )
        dialog.exec()

    # -------------------------
    # Downloads
    # -------------------------

    def handle_download(self, request):
        folder = QStandardPaths.writableLocation(
            QStandardPaths.StandardLocation.DownloadLocation
        )

        name = unique_name(folder, request.downloadFileName() or "download")

        request.setDownloadDirectory(folder)
        request.setDownloadFileName(name)
        request.accept()

        record = {
            "name": name,
            "path": os.path.join(folder, name),
            "received": 0,
            "total": 0,
            "state": "active",
            "request": request
        }

        self.downloads.append(record)

        for signal in (
            request.receivedBytesChanged,
            request.totalBytesChanged,
            request.stateChanged
        ):
            signal.connect(
                lambda *args, record=record, request=request:
                self.update_download(record, request)
            )

        self.statusBar().showMessage("Downloading " + name, 3000)

    def update_download(self, record, request):
        try:
            record["received"] = request.receivedBytes()
            record["total"] = request.totalBytes()
            state = request.state()
        except RuntimeError:
            return

        states = QWebEngineDownloadRequest.DownloadState

        if state == states.DownloadCompleted:
            record["state"] = "done"
        elif state == states.DownloadCancelled:
            record["state"] = "cancelled"
        elif state == states.DownloadInterrupted:
            record["state"] = "failed"
        else:
            record["state"] = "active"

    def show_downloads(self):
        dialog = DownloadsDialog(self, self.downloads)
        dialog.show()


# =============================
# Start Cosmos
# =============================

if __name__ == "__main__":
    app = QApplication(sys.argv)
    app.setWindowIcon(QIcon(LOGO_FILE))

    # First run: download the big blocklist automatically
    if not os.path.exists(BLOCKLIST_FILE):
        ADBLOCK.download_list()

    window = Cosmos()
    Cosmos.windows.append(window)
    window.show()

    sys.exit(app.exec())
