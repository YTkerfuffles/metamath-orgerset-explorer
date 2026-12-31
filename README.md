# Metamath · Orgerset Explorer

[Open the live explorer](https://ytkerfuffles.github.io/metamath-orgerset-explorer/)

Browse Orgerset, search statements, inspect Metamath proof pages, and
check definitions. You can also open your own files or folders; those files stay
in your browser. No batch file or Python installation is needed to use the website.
The website opens Orgerset automatically with the other controls collapsed.
The first load in each tab shows progress. **Show controls** opens search,
database selection, the definition audit and premise counts. **Go by label**
and **Go by number** are always available once the database is ready.
The publisher prepares native Metamath pages for every Orgerset assertion.
Opening a proof downloads just its index and a compressed group of pages.
Large proofs and reference lists display in ranges on both desktop and mobile.
Private files still use the local Python checker in the browser.

The Windows launcher opens the file-selection UI by default. Orgerset is the only
bundled database. On a statement page, Previous and Next follow the global
statement numbers across all theorem-list pages. The first has no Previous link;
the last has no Next link.

## Essential premises and counts

Open the verified report or wait for the prepared audit to become ready.
Choose **Show essential premises** for a theorem. The table includes logical
axioms and audit exceptions used in its proof, the definitions needed to
read the theorem and the retained premises (including hypotheses), and the
logical premises of the conservativity proofs for omitted definitions.
The tracer works backwards, eliminating proof-only definitions even in the
supporting proofs. Expand the lists of supporting theorems and eliminated
definitions to inspect the steps. Syntax rules are implicit. The result
gives sufficient logical premises under the elimination argument. It need
not be minimal. It can include definitions the stored proof never cites
when they are needed to interpret the theorem or a retained premise.

**Generate premise counts** counts each theorem once per logical premise,
even when it uses the premise through several paths. Select **Theorems using
this essential premise** to sort most-used first, then again for least-used
first. Equal counts follow source order. **Hide syntax declarations** leaves
only logical premises.

**Cumulative theorems by uses** counts each logical theorem once, at the
last essential premise it needs in the ranking. If a theorem needs premises
ranked 2, 4 and 9, it first counts at rank 9. The column starts with the most
used first and follows the direction of the uses sort. **Source order**
restores the original rows and the most-used-first ranking. The last two
cumulative columns always use the database's original order.

If a premise requires an earlier definition, every theorem counted for
the premise also counts that definition. Sorting highest first with ties
in source order therefore preserves these dependencies. The mutually
referring foundations `df-cleq` and `df-clel` have identical counts.
Treat that pair as a single foundation when interpreting the ranking.
The ranking describes essential logical premises. To check an elimination
step, use the certificate for the equation being removed.

## Reading a proof of independence

Each certificate fixes its ordinary definition scope by recursively
expanding the right side of the defining equation. Only earlier definitions
in that expansion, earlier logical axioms and the applicable foundations
(`df-bi`, `df-clab`, `df-cleq`, `df-clel`) may supply logical proof leaves.
A helper's original proof cannot add to this scope. When necessary the
checker constructs a new proof of the same helper statement, checks its
hypotheses and distinct-variable conditions and replays all the steps.

For example, open `df-xp`. Steps 1 to 4 rename the first variable and
steps 5 to 8 rename the second. Step 9 combines the equalities. Select
`cbvopab1v` in step 4 to see its proof. Following `opeq1` there opens
the proof of equality of ordered pairs used for this comparison. Neither
proof needs `df-fal`.

Select a number under **Hyp** to see the earlier step it uses. Open a
formula for substitutions and distinct variable pairs. Long proofs show
30 steps at a time. **Back** returns to the proof you were reading.
**Premises used in the proof** lists the logical assumptions. The ordinary
statement browser still shows the original database proofs.

Run `python checks/verify_definition_proofs.py --appendix comparisons.mm`
to check the generated proofs with native Metamath and save the verified
appendix. Choose a new filename. To replay it separately, append it to a
copy of the matching database and run `verify proof *` after reading the
combined file. The verifier checks these particular derivations. The general
elimination argument and its assumptions are in
[the conservativity review](checks/conservativity-review.md).

See the statement reviews for [measure theory, probability and geometry](checks/theorem-review-measure-geometry.md)
and [analysis, algebra, number theory and the Pearson limits](checks/theorem-review-analysis.md).

## Updating the website

1. Edit your complete Orgerset source outside this checkout. From this directory
   run `python tools/orgerset.py split ../orgerset.mm` and then
   `python tools/orgerset.py check ../orgerset.mm`. Substitute your source path
   as needed. Other databases still go in the root with relative includes.
2. For Orgerset run `python checks/generate_audit.py` to regenerate the compressed
   report with the bundled browser verifier and strict grammar. This also records
   the parsed constructors for a cross-check during publication. To verify the concrete comparison
   proofs with the bundled Windows executable run `python checks/verify_definition_proofs.py`.
   Alternatively, generate an audit using the local explorer or the live website and put the
   saved audit JSON in the repository root beside the database. The JSON filename
   does not have to match the database filename: source hashes determine the match.
3. Stage `orgerset/` and `orgerset.mm.definition-audit.json.gz` together.
   Commit and push to `main`. Never force-add the ignored root `orgerset.mm`.

Git stores one file per top-level TOC heading under `orgerset/`. The first
file starts with the preamble. Each file continues through its subsections
up to the next top-level heading or the end of the source. These are exact
byte ranges, so do not normalize whitespace, insert separators or edit them
individually. The ordered manifest records titles, filenames and SHA-256
hashes for the parts and complete source. Splitting refreshes the ignored
local copy if it still matches the previous manifest.

After cloning, run `python tools/orgerset.py join` before using the Python
tools. This also runs automatically in the Windows launcher and Pages build.
If an existing local copy differs, move it aside and reconcile any edits
before joining again. Pages verifies and joins the files on the runner
before computing its cache key. Browsers still use the prepared indexes
and pages. Audits still identify the single reconstructed `orgerset.mm`.

GitHub Actions builds and publishes the website automatically. The build
reuses checked pages for interface changes. Editing the database, an included
file, the audit or the renderer changes the cache key. Orgerset requires a
matching prepared audit before a new database revision can go live. When a visitor
opens a database, its matching prepared audit loads automatically after checking
its source contents and checker/verifier versions. No audit computation is needed.
Reports for a different source revision or incompatible checker are not advertised.
For other databases without a matching report, visitors can generate an audit in their browser.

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

To test the full publication locally, use Python 3.12 and a C compiler
available as `cc` or selected with `CC`. For a quicker local export with
on-demand proof rendering, omit `--statements` and `--require-statements`.

```powershell
python tools/orgerset.py join
python build_static_site.py --output _site --compress --statements
python checks/validate_site.py --require-statements
python checks/test_published_views.py --site _site
python checks/check_premise_order.py _site
python -m http.server 8766 --directory _site
```

Open `http://localhost:8766/`. Opening HTML directly as a file does not work.
With Node available the export includes native theorem lists. The export
also includes checksum-verified blocks for the audit summary, certificates
and premise tables. Browsing them does not download or parse the full JSON.
Run `python -m unittest discover` and `node --test checks/*.cjs` for regression
tests. For optional end-to-end browser checks see `checks/test_mobile_browser.cjs`.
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
