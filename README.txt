METAMATH PROOF EXPLORER

Double-click Start Browser.bat. Keep its terminal open while browsing.
Python 3.10 or newer is required. The launcher opens the links home page;
it reuses a server only when its project path and loaded code match.
If another server uses port 8765 it chooses another available port.

DATABASES AND PROOF PAGES
Put complete .mm databases in this folder. They appear in the selector.
Included source files may be in subfolders; keep them inside this folder.
The explorer uses Metamath's actual HTML generator, including for private
imports. Selected-file typesetting declarations take precedence; otherwise
matching declarations from other available files are used, and conflicts
fall back to ordinary undeclared-token rendering.

Choose files opens private files in the visitor's browser. Their contents
are not uploaded or written into another visitor's database selection.
Native generated pages use a temporary operating-system directory for the
server session. Source edits invalidate those pages. There is no project
.cache directory and no separate native definition-audit workflow.

DEFINITION AUDITS
Every Definition audit link opens the browser audit page with the originating
database selected. It automatically searches JSON files in this folder for
a completed report with matching source hashes and compatible checker and
verifier versions. It opens a matching report without generating another.
If none matches, the browser generates the report with live progress.
Opening a database normally also preloads a matching report, while leaving
the statement explorer visible until View prepared definition audit is chosen.

Save audit JSON downloads a signed save when signing is available, or plain
JSON when it is not. A download link remains available if the browser does
not start the download automatically. Plain reports can be published beside
the matching database. Import audit JSON restores signed files after checking
source contents, checker versions and the signature. Private saves require the same browser profile and website
origin because their signing key is stored there. A report advertised by
the website is instead checked against that website's report checksum.
Stop keeps the selection; Reload database or the next action can reopen it.
Changing databases clears the loaded report. No automatic persistent audit
store is created: keep a JSON explicitly when you want to reuse a result.

The report verifies proofs and grammar before checking definitions. It
lists exceptions at the top and links concrete justification proofs for
individual dummy occurrences. Shared elementary rules are listed separately.
Read AUDIT-IMPLEMENTATION.txt for the detailed future-maintainer handover.

PUBLISHING THIS PROJECT
Place a completed audit JSON beside its matching database. Export using:
  python build_static_site.py --output published --compress
Serve the exported folder over HTTP(S). Export records matching prepared
reports in its database manifest and copies them into the static site.
Visitors reuse those reports; their private imports run in their browser.
Re-export after changing source files or replacing a prepared report.
For GitHub Pages, commit the database and matching audit JSON (or JSON.gz)
to the metamath-orgerset-explorer repository root and push main. Its GitHub
Actions workflow exports and publishes automatically; no manual export is needed.
The website checks and loads matching reports after their databases open.
See that repository's README.md for update instructions and large-audit compression.
The local Python server and the exported static site are distinct delivery
methods for the same browser audit UI and checker.

MANUAL START AND CHECKS
  python site_server.py
  python site_server.py --port 8766 --no-browser
  python -m unittest discover
Restart through Start Browser.bat after changing Python server code.
The launcher avoids silently reusing a server running older code.
Metamath engine and traditional page assets originate at https://us.metamath.org/
