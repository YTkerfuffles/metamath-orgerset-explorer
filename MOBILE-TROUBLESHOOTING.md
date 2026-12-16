# Orgerset Explorer mobile troubleshooting log

December 8–9, 2026. This records the reported site failures, the results of each
attempt, and the build and test errors that affected the investigation. The site
was restored to the December 7 baseline (`ea93a19`) in `9b55756`, with a mobile
notice on the homepage. The attempted code is in [mobile-fix-attempt.zip](mobile-fix-attempt.zip).
Its `commits.mbox` contains the full 20-commit sequence, and `unfinished-audit.patch`
contains the unpublished audit work. The archive lives in the repo outside the
published site.

## December 16, 2026

A phone reported a stack error while opening `pascalbrlem36` after a
successful read. The trace reached `parseProof` through `traceProofWork`
in the WebAssembly renderer. Loading the contents alone did not test that path.

The Pages build now typesets every published Orgerset statement with the
pinned Metamath sources. It computes proof dependencies once, streams HTML
into compressed groups and checks each title against the ordered labels.
The phone downloads the group for the requested assertion. A missing or
damaged group produces an error. Private imports continue to run locally.

Run `node checks/test_mobile_browser.cjs http://127.0.0.1:8766/ webkit`
against a full export, then repeat with `chromium`. The script blocks the
proof engine and database downloads, jumps to `pascalbrlem36`, opens the
last range and follows a link back into an earlier step. It also checks
first-load progress, the prepared audit and premise navigation.

## Site failures and regressions

| Symptom | Change and observed result |
| --- | --- |
| iPhone Safari automatically refreshed while opening `orgerset.mm`. Desktop already worked. | The original refresh happened before generation of the numbered theorem-list pages. Source inspection found no intentional automatic refresh for this flow. Browser memory pressure was suspected. `91bac31` reduced startup allocations and `ca7eb29` shared repeated parser tokens. A constrained browser test passed, but the phone still reproduced the failure later. The original refresh remained unresolved at rollback. |
| Full native proof export made the website update take too long. | `c5bb71d` generated native pages during publishing so the browser could fetch them individually. The full build took too long to deploy, so `f2a193a` reverted it. The official Metamath site serves pre-generated HTML, which explains why opening a proof there places far less work on the phone. [Official build scripts](https://github.com/metamath/metamath-website-scripts) · [Official `syl` page](https://us.metamath.org/mpeuni/syl.html) |
| Yellow `Metamath exited: 0` during startup, followed by another refresh. | `be3e556` added a recovery path that passed a forced-exit test. The real phone still refreshed. `a80fbc5` then selected a compact parser-based viewer on phones. That viewer introduced additional problems and was subsequently removed. |
| `Downloading orgerset.mm` stalled and then reported `Load failed`. | `83226dd` split the source download into smaller retryable parts, with the original download as a fallback. A test that failed a part deliberately recovered. The phone later paused on part 29 of 39, then resumed on its own. That pause did not establish a failed part or a permanent fix. |
| `Loading browser runtime` stalled at one file downloaded, with `python_stdlib.zip` and `pyodide.asm.wasm` each at 0 KiB and unknown size. | `3ff9bf8` split the large Pyodide runtime files into retryable parts. The phone subsequently reached the contents. Later, `bd53967` removed Pyodide from the published Orgerset browsing startup by exporting prepared native input and the statement index. The audit still used Pyodide. |
| The desktop picker listed `orgerset.mm`, but the phone picker stopped listing it. | `2a05090` embedded the published database list and picker option in the homepage. This avoided depending on a separate successful manifest fetch before showing Orgerset. The phone progressed to the multipart download on the next test. |
| The compact contents lacked proper numbering and theorem links. Tapping links produced HTTP 404. A separate native WebKit test also requested `mmtheorems1.html` from the HTTP server and got 404. | `2a05090` repaired compact numbering and routing during the first attempt. `2a996e0` removed that renderer and its fallback entirely after it showed a substitute proof UI. Native link handling was corrected in `a1df01a` so taps in the WebKit frame could be routed to the native generator. Desktop WebKit then opened native pages. The real phone went on to fail at theorem generation. The definition audit remained a separate viewer. |
| `Metamath exited: 0` while “Metamath is reading the database” was displayed. The screenshot ended at “Indexing direct proof references for statement pages…” after 59,953,576 bytes and 680,091 statements had been read. | `a1df01a` split the native and checker workers. `b8fc9e2` moved `READ` ahead of the interactive prompt. Neither cleared the phone error. `0698b2b` deferred the reverse proof-reference scan to the requested theorem and preserved native usage links. The phone then made it past `READ` and into theorem-list generation. The exit code and last log line did not identify the underlying reason for the process ending. |
| iPhone refreshed at page 248 while generating the contents and numbered lists. | `f866482` added selectable Low-memory mode, recommended for mobile. It generated the native contents and one numbered list at a time. Sample native list output matched the eager generator, and the iPhone reached the contents. The theorem links still restarted the page when tapped. |
| Tapping any theorem link from the native contents restarted the process. **Go by label** for `syl` also stalled at “Metamath is generating the page” and refreshed. | The direct label test established that the failure could occur without following a contents link. `c29b545` bounded the native proof frame, kept scrolling inside large proofs, and narrowed the exact-label usage query. The phone still refreshed. `bd53967` later sped up startup with prepared source and search data, while keeping the native generator. It did not by itself clear the theorem failure. |
| Desktop displayed “Loading published audit for orgerset.mm…” for over a minute, then “Failed to fetch Click Definition audit and binding again to compute a fresh audit.” | The user later opened the audit on desktop with Low-memory mode off. The exact cause of the failed fetch was not established. `ef8c76b` restored the December 7 browser and checker path outside Low-memory mode. The restored path loaded the complete prepared audit in desktop Chrome. `9b55756` subsequently made that path the only one again. |
| iPhone refreshed on **Definition audit and binding**. It still failed once `syl` was working. | `ef8c76b` moved the low-memory prepared audit download, decompression and checksum into the checker worker and added retry and progress. The roughly 5.8 MB download expands to 130,221,994 bytes. Desktop WebKit loaded all 1,363 unique definitions even on the later live stack build. The user still reported iPhone audit failure. An unfinished approach to load the summary and individual certificates separately was archived before it was published or physically tested. |
| `syl` returned `Metamath exited: 0`; the screenshot ended with “Reading HTML bibliographic tags from file \"mmset.html\"…” after “Creating HTML file \"syl.html\"…”. | `6d688d8` preloaded the native bibliography files before `READ`. WebKit confirmed that `mmset.html` was staged and did not need a second request during `syl`. The iPhone returned the same error. `6fc9d87` replaced the interactive terminal with direct native commands. The next iPhone failure was a stack error. |
| iPhone opening `syl` reported `Maximum call stack size exceeded`. The preceding status was not captured. | `d6403da` increased the native WASM stack to 512 KiB, added stage-specific diagnostics, and displayed large generated proofs in a bounded Blob-backed frame. The native `syl` output matched byte for byte and retained all 16,870 links. The user confirmed that `syl` opened on the iPhone after this release. Because the stack and display changes shipped together and the failing stage was unknown, the successful retest cannot isolate which change mattered. |
| `pascalbrlem36`, a large theorem, still failed to open. | No error text or failing stage was captured for this theorem. The user requested a rollback and an end to the mobile work. The theorem was not verified on the phone after rollback. |

## Build and diagnosis errors

| Error or misleading result | Handling |
| --- | --- |
| The initial working directory was outside the Git checkout. Network-restricted commands also returned `Could not resolve host: github.com`. | Git commands were run from `metamath-orgerset-explorer`. Later approved Git pushes and public release probes succeeded. |
| The local shell had no usable WSL distribution or standalone compiler on `PATH`. An intermediate WASM build directory contained a zero-byte output. | Used the bundled native executable for size probes and the Emscripten SDK for WASM builds. Verified completed artifacts against their provenance and, after publishing, against the served WASM checksum. |
| The first page-export test failed its audit download assertion (`0 !== 1`). A later navigation test failed with `ReferenceError: navigator is not defined`. | Added the missing `ensureReport` stub to the download harness and a `navigator` fixture to the Node VM navigation test used in the mobile branch. |
| The link repair initially failed `node --check` with `Identifier 'target' has already been declared`. | Renamed the event-target variable before publishing the picker and link repair. |
| A static export unit test failed with `FileNotFoundError` in a minimal fixture after adding low-memory Python files. | In `ef8c76b`, the fixture disabled the added low-memory module list alongside its existing disabled module lists. |
| A WebKit navigation assertion counted iframe loads as repeated top-level navigations. Other preview probes timed out or read an outdated page. | Counted main-frame navigation requests specifically, checked the served script/release before exercising it, and reran against the correct preview or live export. For the audit, counted unique certificate labels because exceptions and unused definitions can also appear in the full list. |
| Native command testing produced `RuntimeError: unreachable` after generating `syl`, even though the HTML was available. | Reproduced in Node. The low-memory native command worker stopped using the terminal’s periodic `emscripten_sleep(0)` yield. The separate worker still supported asynchronous include loading, and direct-command tests passed with the same `syl` output. This was a reproduced runtime failure, distinct from the later stack error reported on the phone. |
| PowerShell live probes failed on case-distinct keys such as `E.` and `e.` and subsequently reported null indexing or a checker mismatch. Another probe tried to assign to the read-only `$HOME` variable. | Used case-sensitive JSON parsing or Python for release checks, and used a task-specific variable for the homepage response. The initial probe outputs did not establish a site regression. |
| Windows searches returned error 123 for raw wildcard paths. Some search probes exited 1 because the text was absent. `psutil` and `gh` were unavailable. | Used `rg -g` filters with existing directories, read no-match results as such, and used available browser/process tooling and the GitHub Actions API for follow-up checks. |
| `validate_site.py` rejected `__pycache__` in the scratch `_site` tree. Git whitespace checks flagged CRLF or whitespace in generated/vendor files. | Validated the actual export with `--site` pointing at its dedicated directory. Preserved the December 7 homepage line endings and checked the rollback with `core.whitespace=cr-at-eol`. The generated and vendor files from the attempt were archived. |
| Release probes sometimes returned the previous page or “still publishing.” | Followed the GitHub Actions build and deploy and repeated the probe once Pages served the expected version. The final live rollback verification matched its JavaScript byte for byte and confirmed that the mobile scripts and archive were absent from the public site. |

The rollback passed 127 Python tests, six JavaScript checks and the static export
validator. Physical iPhone results above apply to the cited experimental builds.

## December 16 follow-up

The published Orgerset now uses the same browsing path on phones and desktops.
The exporter runs the native Metamath WebAssembly renderer under Node to make
the contents and the numbered lists. The browser initially fetches the assertion
labels and the contents. In the December 16 test these two compressed downloads
totalled about 287 KiB. Search descriptions load on the first text search. The
first statement opens the native renderer and downloads the prepared source in
independently checked, retryable parts. This still requires enough memory for
Metamath to read the full database. Python-only local exports generate the
lists on demand. Visitor-supplied databases still use the local Python checker.

The renderer uses the direct commands, bibliography staging, deferred usage
lookup and 512 KiB stack from the archived December 9 build. It releases each
displayed page from its virtual filesystem. Very large native tables are
divided into ranges before they reach the DOM. The range controls preserve
the original formulas, links and step numbers. Following a hypothesis link
opens the corresponding range. Published audit views load separately, so
opening a certificate does not require a full report import.

Touch-browser tests in Chromium and WebKit at 390 × 844 opened the contents,
followed the link to the first native list, displayed `syl` and advanced through
its references. For `pascalbrlem36` the renderer produced 8.7 MB of HTML. Both
engines displayed the last of 1,208 steps and followed a link back to step 691.
These tests used mobile emulation. A physical iPhone retest is still needed
to establish the memory limit on that device.

To repeat the test with Playwright installed, serve the exported site locally,
then run `node checks/test_mobile_browser.cjs http://127.0.0.1:8766/ webkit`.
Change `webkit` to `chromium` for the second engine. Add `--private` to test
an in-memory sample file, including following a proof link and going Back.
