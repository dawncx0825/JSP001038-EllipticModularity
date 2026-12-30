# Elliptic curves in the cohomology of GL₂ over a number field

Xiru An (Dawn), with OpenAI Codex · [JSP-001038](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-1001-1022.md#JSP-001038) · [MathDB solution](https://mathdb.com/p/h20b396b879a#s1)

Let $K$ be a number field and let $E/K$ be an elliptic curve with $\operatorname{End}_K(E)=\mathbb Z$. The target is [Thorne's Conjecture 2.6](https://www.dpmms.cam.ac.uk/~jat58/EMS.pdf#page=7). It asks for an equivariant injection from the finite adelic representation attached to $E$ by local Langlands into the complexified rational cohomology of the adelic tower.

[CheckJSP.lean](lean/CheckJSP.lean) states the claim with the curve, endomorphisms, injections and local matrix identities written out. It also gives $2^{r_1}$ copies in degree $r_1+r_2$. The same finite representation works for all auxiliary primes. At a place away from the auxiliary prime the same change of basis intertwines monodromy and the Weil action with the positive half-norm twist.

## Proof and review

| Material | Entry point |
| --- | --- |
| Mathematical manuscript | [Submitted PDF](paper/Modularity.pdf) and [Typst source](paper/Modularity.typ) |
| Lean proof | [Solution.lean](lean/Solution.lean), `JSP1038.jsp_001038` |
| Expanded verification theorem | [CheckJSP.lean](lean/CheckJSP.lean), `check_JSP001038` |
| Comparison with the problem | [Hypotheses, spaces and normalizations](lean/STATEMENT.md) |
| Arithmetic and analytic sources | [Attribution](lean/SOURCES.md) and [offline source companion](paper/upstream/README.md) |
| Build | [Reproduction instructions](lean/REPRODUCE.md) |
| Evidence | [Build and inspection records](logs/README.md) |

The paper is the version posted before the Lean proof was finished. Its closing statement about verification describes that date. The Lean development supplies a separate detailed argument for descent and non-exactness. It follows the all-place formulation in the prize catalogue. The good-reduction point-count formula in MathDB's overview is discussed in the paper. The Lean target uses the degree-one étale representation and its local parameters.

The arithmetic input is the work of the authors of [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). The manuscript acknowledges [an earlier deduction by justin](https://hexagonmath.org/2612.11276v1). The [credits](lean/SOURCES.md) separate the imported results, adapted proofs and new formal arguments. No priority or prize decision is implied.

## Verification

Lean 4.34.1 checked the proof with the pinned arithmetic library. The final three modules passed kernel replay. Following the expanded theorem through 1,791,605 declarations gave [three standard axioms](logs/inspect.log). The [build results](logs/comparison.log) compare the local artifacts of independent builds.

## Checking the files

Run `python3 check_records.py` at the repository root to compare the sources with the saved evidence. To run Lean itself, follow the [build instructions](lean/REPRODUCE.md). The large upstream build requires substantial resources.

The plain text Lean attachment can be extracted with `python3 transcript.py unpack JSP001038-Lean.txt extracted` and compared with this repository using `diff -qr lean extracted` in a clean checkout. The script writes files without executing their contents.
