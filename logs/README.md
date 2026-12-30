# Verification records

These are author-run checks on Linux. The 302 local source and object hashes agree across the recorded builds. There were 676 axiom reports. The separate traversal of the expanded theorem visited 1,791,605 declarations in 67,688 modules and found only `propext`, `Classical.choice` and `Quot.sound`. They concern the theorem in [CheckJSP.lean](../lean/CheckJSP.lean). External review and prize decisions are separate.

## Local proof

* [Original run](original.log) records compilation, axiom output and kernel replay for Geometry, Solution and CheckJSP. [Module hashes](assembled-hashes.json) maps the local module name to the SHA-256 of its source and its compiled object in this run.
* [Clean build](build.log) uses the exported [driver](../lean/reproduce.py) with `--prebuilt --jobs 7 --out fresh`. The output directory was new. The search path consisted of that directory, the original gln objects and the Mathlib environment. Each verified line gives the module, object digest and number of explicit axiom reports. The driver treats warnings as errors and replays the three final modules with `leanchecker -v`. The axiom reports include intermediate statements and repeated target checks.
* [Dependency inspection](inspect.log) starts at `check_JSP001038`. This pass used the objects in a separate isolated build, compared byte for byte by SHA-256 with the fresh build. The [inspector](../lean/InspectProof.lean) reads types and proof bodies from the kernel environment, including opaque bodies. [Counts](counts.tsv) groups the visited declarations by module. The inspector is separate from the proof. This traversal checks dependencies. It does not independently recompile upstream proofs.
* [Local comparison](comparison.log) checks the saved records against this tree. Run `python3 check_records.py` at the repository root. See [REPRODUCE.md](../lean/REPRODUCE.md) to rebuild.

## Arithmetic dependencies

[Git tree check](upstream-check.txt) identifies the upstream archive. Its 128,001 figure concerns the larger Results.Main graph. This proof takes the forward direction of abelian modularity and local compatibility directly. The [build snapshot](forward.json) covers the 73,078 upstream modules required here. The [inventory](upstream.tsv.gz) is a compressed tab-separated table of module, source SHA-256 and object SHA-256. [Object verification](audit-forward.log) compares each object to its build record. [Source comparison](upstream-compare.log) traverses the archive independently and checks the corresponding source hashes. The source table digest covers the sorted lines `module<TAB>source hash<LF>` in UTF-8. No upstream Challenge module belongs to this graph.

[Paper check](paper-check.txt) compares the manuscript links to the pinned archive. It is a document integrity check.
