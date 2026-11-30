# Metamath · Orgerset Explorer

[Open the live explorer](https://ytkerfuffles.github.io/metamath-orgerset-explorer/)

Browse `orgerset.mm`, `set.mm`, and the conservativity examples, inspect generated
Metamath proof pages, search statements, and check definitions. You can also open
your own files or folders; those files are processed in your browser and are not
uploaded. Use a current desktop browser for large databases and audits.

The website runs the explorer's Python checker through Pyodide and the upstream
Metamath HTML generator through WebAssembly. It needs no batch file, Python
installation, or server backend. The first database load downloads the runtime.
Database parsing and full audits can take time, depending on your computer.

The matching prepared `set.mm` audit is included. Audits without a prepared report
run in the visitor's browser, as on the local explorer. The older conservativity
example is retained for comparison with the corrected example.

## Hosting and updates

GitHub Pages publishes `main` → `/docs`. The `docs` directory is the complete static
site. `.nojekyll` preserves all runtime files and traditional Metamath assets.
Database bundles and prepared audits are gzip files decoded by the browser;
prepared reports are checked against their original, uncompressed SHA-256 hashes.

The GitHub Pages URL above can be used now to test the site before connecting a
custom domain. A custom domain can be set later in this repository's Settings →
Pages. Signed private audit saves belong to the browser profile and website origin
where they were created; moving to another hostname requires a fresh signed save.

To regenerate from the maintained local explorer, run from its folder:

```powershell
python build_static_site.py --output ../metamath-orgerset-explorer/docs --compress
```

Place completed audit JSON files beside their matching `.mm` files in that local
explorer folder before exporting. Export discovers reports with matching source
hashes and compatible checker/verifier versions; the website automatically loads
the matching report when its database opens. Export and publish again whenever
you add or replace a database or its audit.

Export to a fresh directory when removing or renaming databases, so old generated
files are not retained. Review the exported files, run the validation below, then
commit and push `main`. GitHub Pages redeploys automatically.

```powershell
python checks/validate_site.py
python -m http.server 8766 --directory docs
```

For local preview, open `http://localhost:8766/`. Opening `index.html` directly as a
file does not work because browsers require HTTP(S) for workers and asset loading.

## Bundled third-party software

Runtime licenses are included under `docs/vendor/`. The Metamath WebAssembly
distribution includes its GPL license, corresponding source archive, and build
provenance. Traditional Metamath assets and the XITS font are retained from the
local explorer. Database notices and contributor credits remain in the bundled
database sources. Read [the conservativity proof](docs/conservativity.pdf) for the
definition checker's theorem and worked example.
