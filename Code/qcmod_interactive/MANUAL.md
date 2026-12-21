# The QCMod interface for X_ns^+(N): manual

This is the local browser interface of the `qcmod-xnsplus` repository for
experimenting with X_ns^+(N). Read the repository README.md and
Code/local_height_assumptions.txt first. Paths below are relative to the
repository root.

## Open it

1. Use Python 3.11 or newer on macOS, Linux or WSL. On Windows, both Magma and
   Python must be installed inside WSL; native Windows process control is not
   implemented. Python uses only its standard library. Do not install packages.
2. Run `python3 start.py --check` with the repository root as the working directory.
   This checks MANIFEST.json and runs a small Magma calculation, including a
   modular-symbols construction. It does not start a QC computation.
3. Magma is found on PATH or in the standard macOS installation. If needed,
   locate the user's existing executable/launcher and pass
   `python3 start.py --magma "/full/path/to/magma"`. A QCMOD_MAGMA environment
   variable also works. The launcher remembers the path locally. Preserve
   existing Magma library/licence environment settings. Never copy a licence,
   binary or password file from another person or computer into this kit.
4. Run `python3 start.py`. Open the printed localhost URL if a browser does
   not open automatically. The server detaches from the terminal. Agents with
   browser tools can use `--no-browser`, read the URL and open it themselves.
   If an agent environment suspends its subprocesses, start this command in
   the user's normal terminal. The interface opens a loopback-only HTTP server.

If the agent's sandbox blocks loopback binding or process sampling, request
the environment's permission for this local server and its owned Magma test,
or launch from the user's normal terminal. Do not change the code or bind a
public address to work around a sandbox restriction.

No account, external server or network download is needed. A failing check
must be fixed before Submit. Report the exact error; do not bypass file hashes
or substitute another engine or local-height implementation. If the error
concerns the local Magma licence or its databases, repair that installation
first. Magma itself is not part of the distribution.

## Preserve the interface

The two HTML pages and every file under Code/qcmod_interactive/assets are
pinned in MANIFEST.json. Preserve them. The kit includes
KaTeX, its mathematical fonts, and its licence. The design uses system fonts
for some nonmathematical text; their glyphs depend on the operating system.

The portable backend reads compact source-checked geometric menu exports.
Their source hashes are recorded in each level's Interface data/N*.json.
These exports preserve the menu values, point coordinates, disk inventories,
ordinarity and necessary fitting counts. Historical timing summaries are
display advice only. Their large original proof archives and raw timing logs
are not included, and this kit does not independently replay those archives.
Paths in these exports and in catalogue.json that begin with
`Geometric certificates/` or `Point data/` name records in those archives.
N13 selection retains the exact smooth-quartic geometry checks. Every new
submission performs fresh native preparation and arithmetic checks.

## Use it

Choose a level from the level buttons. Select a model and admissible working prime,
then press Enter to reveal points and run settings. Each model name opens its
exact Magma source. All seven levels have models. The run connection exists
for N=13,17,19,23,29. Of 73 model/prime previews, 62 pass the preliminary
two-fitting-point count bound; the other 11 remain disabled. N=31 and N=37 currently have
model browsing only; a verified CM-to-graph run adapter is missing. Do not
enable those runs by bypassing the readiness check.

Choose one eligible base point, leave exactly two eligible non-base points
for fitting, and reserve every other eligible point as a control. Respect
disabled points and the displayed fitting-count bound. This is only a
necessary count check; the native fitting-rank check remains mandatory.
No point roles or rank answer are preselected.

Record whether the researcher has checked rank(J(Q)) = genus. A No answer
continues conditionally. A Yes answer records the researcher's check; it
does not prove the local-height premises. The logarithm-map premise is
certified by the run itself, given the rank, through the tensor-selection
certificate (QCI_LOGARITHM_MODULE_CERTIFICATE). Choose working
precision and series truncation separately. The achieved root precision is
measured at completion, and may be lower. Preserve positive-precision guards.
Unit-root splitting requires ordinary reduction. The other splitting choice
is Hecke-equivariant; the Iwasawa logarithm is fixed.

Choose an execution budget. A finite budget limits total Magma CPU across
preparation and calculation. Unlimited imposes no CPU, elapsed-time or RSS
cutoff. Do not start an unsolicited large run merely to open or inspect the
interface. The researcher's choices and Submit authorize a new computation.
After Submit, check that the dashboard advances into real native preparation;
a saved configuration alone is not a running computation.

Each run gets its own fresh directory under Code/Data/interactive_runs/.
Do not move the kit during a run. The generated Magma driver and frozen
evidence use absolute paths inside that run. Multiple independent campaigns
are supported; never kill unrelated Magma processes.

## Arithmetic contract

The native engine is the QCMod fork as audited and corrected on 21–23
October 2026 (precision accounting of the corrected Section 4, defined in the README: certified root
isolation, Hodge-filtration and splitting precision, exact Hecke-equivariant
splitting, Frobenius and Coleman-integral bounds), restricted to the X_ns^+(N)
modules and examples under Code/QCMod (81 Magma files).
Code/qcmod_interactive/baseline_manifest.json lists their hashes, and
QCMod_changes_detailed.md documents every change from the published QCMod
code. Each run copies the engine sources, the pinned Code/LocalHeights_nsplus.m
and the selected model and CM inputs into its own directory; the generated
driver loads xnsplus_geometry.m, xnsplus_checks.m and xnsplus_local.m. The
runner adds local Magma discovery, optional macOS sleep prevention and
platform-correct memory units.

Use exactly Code/LocalHeights_nsplus.m, SHA-256
9bd9a1fce4045ddc64c90e2183f9d8d86a6e1224130eb2b05f88143a46c976c1.
Every production run records its actual source path/hash, recomputes its
graph and monic trace-zero powers, checks every final and auxiliary
polynomial exactly, and normalizes at the chosen base. Do not supply cached
heights, polynomials, cohomology, splittings or historical QC checkpoints.
Zero away-height targets require a successful fresh exact check.

CM component/height resolution applies only to the base and fitting points.
Controls are excluded from fitting, height observations, prescribed targets
and rational-point seeds. Match their coordinates only after independent
all-target searches and common-root intersection. Never change the point
partition, sign, model, prime or precision after a failed check without a new
explicit run. Missing controls trigger a visible alert and stop that campaign.
Retain the evidence. Unresolved precision is distinct from a certified failure.

Keep ordinary rank, consistency, precision and root checks enabled. Optional
dense cohomology validation and the direct logarithm-rank certificate default
off; the logarithm map is certified indirectly by the tensor-selection
certificate, which needs no extra known points. This kit does not provide an independent end-to-end certification.
The separate local-height assumptions file records the adopted horizontal
specialization theorem and the fixed QCMod sign/base/logarithm convention.

## Monitor, stop and recover

The dashboard has seven phase timers, the current substeps, memory reporting,
and links to result and coding-agent reports. CPU, elapsed time and memory are
different quantities. Do not add inclusive child timers or sequential memory
peaks. On Linux the native peak RSS is converted from KiB to bytes; on macOS
it is already bytes. For an unusual launcher that spawns a child rather than
executing Magma, OS sampling can describe the launcher; prefer its native
binary with the appropriate installation environment when available.

Keep a run page open. An explicit close notification for the last page stops
that run after a ten-second reload grace. Sleep, stale heartbeats, lost sockets
and display-server failure do not by themselves cancel native arithmetic.
Use Stop for deliberate cancellation. Stopped or failed attempts are retained.

Rerunning start.py reconnects to this kit's display server or starts a new
display server. It never restarts or resumes arithmetic. Saved /run?run=...
links remain usable on the new server; its port may change. After a display
restart, use the new server's address with the saved /run?run=... suffix.
After a machine restart or killed native process, do not call an old run
resumable unless a separate, explicitly requested replay has been validated.
For local diagnosis read Code/Data/interactive_runs/interface_server/ and the
campaign's controller.log, failure.txt, and stage execution/magma.log.

## Report correctly

At completion or failure, inspect report.md, coding_agent_report.md, the
structured report and native evidence. Report the exact source release,
model, prime, selected point roles, working/series and achieved precision,
local-height/logarithm/rank premises, chart/residue-disk coverage, omissions,
remaining candidates, blind control recovery, CPU and recorded memory.
An exit code of zero is not a complete proper-curve point determination.
Never call omitted disks empty or unresolved roots certified.

A finished run on a unipatch, with every disk resolved, no remaining candidate
and every control recovered, shows the determination statement on the
dashboard and in report.md: the rational points of X_ns^+(N) have been
provably computed, with the points and the premises listed. No second model is
needed on a unipatch. When the rank was not recorded as checked, the statement
says that it is conditional on rank J(Q) = g.

If rank was not checked, include: “Any determination of rational points in
the covered residue disks is conditional on the assumption that the rank of
the Jacobian over Q equals the genus g.” Distinguish a successful executable,
checked inputs and independent mathematical certification.

## Files and sharing

MANIFEST.json pins start.py and every tracked file under Code/ and
Models for X_ns+(N)/; start.py refuses to start if any of them changed. After
a deliberate change, run `python3 update_manifests.py` from the repository
root, which also rewrites SHA256SUMS. Keep geometric equations/maps/CM point
lists separate from runtime choices and arithmetic.
Code/Data is generated locally and intentionally absent from the repository
(.gitignore excludes it). To share again, share the repository; do not
accidentally include local settings, runs, private licences or large
checkpoints. Preserve useful
failed-run evidence locally. No cloud sync is needed.

Do not rewrite the visual assets, silently migrate an engine, or weaken checks
to make a failure disappear. A deliberate code change needs a regenerated
manifest and relevant matched-input verification.
