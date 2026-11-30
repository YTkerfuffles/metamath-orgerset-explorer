# Metamath · Orgerset Explorer

[Open the live explorer](https://ytkerfuffles.github.io/metamath-orgerset-explorer/)

Browse Orgerset and set.mm, search statements, inspect Metamath proof pages, and
check definitions. You can also open your own files or folders; those files stay
in your browser. No batch file or Python installation is needed to use the website.
The first full database load can take a minute or two.

## Updating the website

1. Add or replace a complete `.mm` database in the repository root. Keep any
   included files in their relative subfolders.
2. Generate an audit using the local explorer or the live website, and put the
   saved audit JSON in the repository root beside the database. The JSON filename
   does not have to match the database filename: source hashes determine the match.
3. Commit and push to `main`.

GitHub Actions builds and publishes the website automatically. When a visitor
opens a database, its matching prepared audit loads automatically after checking
its source contents and checker/verifier versions. No audit computation is needed.
Reports for a different source revision or incompatible checker are not advertised.
If there is no matching report, visitors can generate an audit in their browser.

GitHub limits individual files to 100 MB. For a larger audit, run:

```powershell
python compress_audit.py your-audit.json
```

Commit the resulting `your-audit.json.gz` instead of the large JSON. The original
file is kept locally. Both `.json` and `.json.gz` reports are discovered automatically.
The included set.mm report is compressed this way. Reports saved by the browser,
including signed private saves, can be published through this workflow.

[Watch builds and deployment](https://github.com/YTkerfuffles/metamath-orgerset-explorer/actions)

## Running locally

On Windows, double-click **Start Browser.bat** with Python 3.10+ installed. See
`README.txt` for the local explorer's features and audit documentation.

To test the exact static website without publishing:

```powershell
python build_static_site.py --output _site --compress
python checks/validate_site.py
python -m http.server 8766 --directory _site
```

Open `http://localhost:8766/`. Opening HTML directly as a file does not work.
Generated `_site` files, caches, and local runtime state are excluded from Git.
The website runs its Python checker through Pyodide and Metamath's actual HTML
generator through WebAssembly. Production uses the same bundled engines.

## Domain and audit saves

Use the live GitHub Pages address above to test before connecting a domain. A
custom domain can be configured later in Settings → Pages. Private signed audit
saves belong to the browser profile and website origin that created them; changing
hostname requires a fresh signed save. Publisher-provided reports are instead
verified against the checksums in the published database manifest.

## Third-party software

Bundled licenses are retained in `web/vendor/` and `tools/`. The Metamath WebAssembly
distribution includes its GPL license, corresponding source archive, and build
provenance. Database notices and contributor credits remain in the source files.
See `conservativity.pdf` and `AUDIT-IMPLEMENTATION.txt` for the definition checker's
mathematical criterion and implementation.
