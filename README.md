# Metamath · Orgerset Explorer

[Open the live explorer](https://ytkerfuffles.github.io/metamath-orgerset-explorer/)

Browse Orgerset, search statements, inspect Metamath proof pages, and
check definitions. You can also open your own files or folders; those files stay
in your browser. No batch file or Python installation is needed to use the website.
Published statements and proofs open one page at a time. Opening a private
database or first using an audit tool can take a minute or two.

The Windows launcher opens the file-selection UI by default. Orgerset is the only
bundled database. On a statement page, Previous and Next follow the global
statement numbers across all theorem-list pages. The first has no Previous link;
the last has no Next link.

After generating or loading a verified audit, enter a theorem label under
**Essential premises for theorem**. The result lists logical axioms used by its
proof, definitions needed by its statement and essential hypotheses (recursively),
and proof-used audit exceptions. Syntax declarations and certified definitions
that are only auxiliary to the proof are omitted. Each premise links to its page.

## Updating the website

1. Add or replace a complete `.mm` database in the repository root. Keep any
   included files in their relative subfolders.
2. Generate an audit using the local explorer or the live website, and put the
   saved audit JSON in the repository root beside the database. The JSON filename
   does not have to match the database filename: source hashes determine the match.
3. Commit and push to `main`.

GitHub Actions builds and publishes the website automatically. When a visitor
uses an audit tool, the matching prepared audit loads after checking its source
contents and checker/verifier versions. No audit computation is needed.
Reports for a different source revision or incompatible checker are not advertised.
If there is no matching report, visitors can generate an audit in their browser.

To compress an audit on Windows, drag its JSON file onto **Compress Audit.bat**.
The `.json.gz` file is created beside it, and the original is kept.

GitHub limits individual files to 100 MB. Alternatively, use the command:

```powershell
python compress_audit.py your-audit.json
```

Commit the resulting `your-audit.json.gz` instead of the large JSON. The original
file is kept locally. Both `.json` and `.json.gz` reports are discovered automatically.
Reports downloaded by the browser, including plain JSON from HTTP or when
browser storage is unavailable, can be published through this workflow.

[Watch builds and deployment](https://github.com/YTkerfuffles/metamath-orgerset-explorer/actions)

## Running locally

On Windows, double-click **Start Browser.bat** with Python 3.10+ installed. See
`README.txt` for the local explorer's features and audit documentation.

To test the exact static website without publishing, install Node.js for the
Metamath page generation step:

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
See `AUDIT-IMPLEMENTATION.txt` for the definition checker's
mathematical criterion and implementation.
