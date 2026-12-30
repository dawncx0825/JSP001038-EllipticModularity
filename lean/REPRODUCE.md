# Reproducing the Lean check

Use Linux, Python 3.11 or later, Git and Lean with Lake. Run the commands below in the Lean directory. The toolchain file selects Lean v4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib is pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`. Building the 73,078 reachable gln modules is a large computation. Allow substantial time, disk and memory. The original build used a Linux CPU cluster.

## Source inventory

```sh
python3 reproduce.py --plan
```

This verifies SHA-256 hashes and follows local imports from [CheckJSP.lean](CheckJSP.lean). It prints the 32 directly imported gln modules. The checked tree has 302 local proof files, including the independent test. The list excludes diagnostic header substitutions. The verification utility is outside the proof graph.

## Build from source

```sh
git init gln
git -C gln remote add origin https://github.com/constantterm/gln.git
git -C gln fetch --depth 1 origin 9924a353b78b2920c20fdf585ae0e302d6206451
git -C gln checkout --detach FETCH_HEAD
python3 reproduce.py --gln gln --jobs 3 --out build
```

The driver checks the gln revision and Git tree, uses Lake for the Mathlib cache and gln targets, then compiles every local module in dependency order with warnings treated as errors. The jobs argument controls only the local phase. The output directory must be new. Logs include explicit axiom checks and kernel replay via `leanchecker -v` for Geometry, Solution and CheckJSP. Add `--replay-all` to replay each of the other local modules separately as well.

If the unaltered upstream objects and Mathlib have already been built and verified separately, put their absolute directories on `LEAN_PATH` and use `python3 reproduce.py --prebuilt --jobs 3 --out build`. This mode trusts the supplied upstream environment. It is the mode for a build using cached objects and does not verify the Git checkout. Keep every earlier local build and all experimental files off that search path.

## Additional dependency audit

For a standard Lake build of the upstream tree, use the following after the local proof has built.

```sh
root="$PWD"
upstream="$(cd gln && lake env printenv LEAN_PATH)"
export LEAN_PATH="$root/build:$upstream"
lean -DwarningAsError=true --run InspectProof.lean CheckJSP check_JSP001038 counts.tsv
```

The search paths above must be absolute. For a prebuilt tree, prepend the new build directory to the same upstream search path used for compilation. The tool traverses types, bodies, opaque values and inductive declarations in the kernel environment. It records declaration counts by module, rejects unknown or unsafe dependencies, and fails if an axiom outside `propext`, `Classical.choice` and `Quot.sound` is reached. It is an inspection tool and is never imported by the proof. Kernel replay of an individual module checks its new declarations in the imported environment. It does not independently reimplement Lean's kernel.

See [STATEMENT.md](STATEMENT.md) for the hypotheses, conclusions and normalization, and [SOURCES.md](SOURCES.md) for attribution.
