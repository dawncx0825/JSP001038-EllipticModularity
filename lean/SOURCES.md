# Provenance

Xiru An (Dawn) prepared this formalization with OpenAI Codex. The [mathematical manuscript](https://mathdb.com/p/h20b396b879a#s1) records earlier work, including the [note by justin](https://hexagonmath.org/2612.11276v1). The formalization concerns the precise statement in the prize catalogue. No priority determination is implied.

## Imported results

The anonymous authors of [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) supplied the arithmetic library. This project uses their original declarations from revision `9924a353b78b2920c20fdf585ae0e302d6206451` and the Mathlib revision in its Lake manifest. In particular, the following results and constructions are upstream contributions.

* The period theorem and Faltings comparison, the degree-one étale comparison for abelian varieties, their modularity and local compatibility, and the general arithmetic results used there.
* Local Langlands existence, uniqueness and twist compatibility. The code uses the same Artin map, epsilon factor and Weil group conventions as the pinned library.
* The restricted tensor product theorem, the archimedean classification data, the GL₂ reduction and fundamental domain, and rapid decay of cuspidal functions.
* Mathlib supplies the foundations used for algebra, representation theory, number fields, schemes, topology, smooth forms, integration and group cohomology.

See `imports.json` for directly imported dependencies. In particular the arithmetic proof uses `Results/AllFields/AbelianVarieties/Assembly.lean` (lines 72 and 157), the inputs to the modularity direction in `Results/AllFields/AbelianVarieties/Main.lean` (lines 19–21), and `Results/AllFields/WeilDeligne/Main.lean` (lines 14–19). The first direction suffices. No proof comes from the upstream challenge file.

## Formalization work here

The specialization to a curve with scalar endomorphisms over the given field includes the linear algebra of absolute irreducibility, the dual Tate representation, and the common normalized finite factors. The proof splits the restricted tensor product, identifies the full finite action, proves global irreducibility, and constructs the equivariant cohomology maps with multiplicity. It gives explicit archimedean calculations, comparison with singular cohomology, descent, control of finite-dimensional homology, and the non-exactness argument by integration and cusp truncation. These are implementation credits for this route to the target. They include applications and adaptations of existing mathematics.

## Adapted sources

The Apache 2.0 text is in [GLN-LICENSE](GLN-LICENSE). The imported gln repository is unchanged. Local adaptations use separate names. In particular the name `JSP1038LocalDeRham` isolates the excerpted declarations from the upstream namespace. The section labels in Geometry and Solution record the original file boundaries. The gln source files and line numbers below refer to the revision above.

* [DualComplex.lean, lines 225–460](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/RealGroups/LocallySymmetricDeRham/DualComplex.lean#L225-L460), anonymous authors of constantterm/gln, Apache 2.0. Resolution.lean contains the dimension shifting proof, with smaller imports and one spelling change from `dif_pos h` to `dite_eq_left h`.

* [FiniteSimplicialSets.lean, lines 25–31](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/BaseChange/LefschetzCongruence/SimplicialKTheory/FiniteSimplicialSets.lean#L25-L31), same authors and license. Lifting.lean adapts the simplex homeomorphism using an explicit set of barycentric coordinates.

* [AlternatingFaceMapComplex.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean#L72-L115), copyright 2021 Joël Riou, authors Joël Riou, Adam Topaz and Johan Commelin, Apache 2.0. Singular.lean adapts the sign cancellation proof to ordinary cochains. GLN-LICENSE reproduces the Apache 2.0 text.

* [EulerPoincareKernels/Defs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/RealGroups/EulerPoincareKernels/Defs.lean), lines 189–241 and 267–337, anonymous authors of constantterm/gln, Apache 2.0. Exterior.lean adapts these proofs with local imports, namespace and `eps`. Four `if_pos`, seven `if_neg` and two `if_true` uses became `ite_eq_left`, `ite_eq_right` and `ite_true` respectively.

* [ConjugateStar.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/RealGroups/LocallySymmetricDeRham/ConjugateStar.lean), lines 13–19 and 127–136, same authors and license. The `StD.e2` and `J_closed` arguments motivated Hodge.lean. Here the signed complement identity is proved directly on the subset basis.

* ComplexCover.lean adapts the local rational covering argument to complex cochains. Its `deltaC_sq` cancellation proof follows the same [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean#L72-L115) as Singular.lean, copyright 2021 Joël Riou, authors Joël Riou, Adam Topaz and Johan Commelin, Apache 2.0.

* Contraction.lean includes [DualComplex.lean 463–558](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/RealGroups/LocallySymmetricDeRham/DualComplex.lean#L463-L558) verbatim after replacing the imports. Partition.lean adapts [BasicForms.lean 466–495](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/RealGroups/LocallySymmetricDeRham/BasicForms.lean#L466-L495). The equivariant reindexing and the partition identity are upstream arguments. Here a single multiplier is transported by conjugation, and local representability recovers the sum as an actual section.

* IntegralPlace.lean uses [Defs.lean 103 and 105](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Ideles/Defs.lean#L103-L105) and [FiniteCompletions.lean 9–29, 37–53, 57–65, 79–96 and 110–128](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Ideles/FiniteCompletions.lean#L9-L128). The imports, namespace, variable context and heartbeat budget changed. Two dependencies were replaced by direct uses of norm_int_le and Valued.toNormedField.norm_le_one_iff. CompactLevel.lean adapts the compactness argument of [FiniteAdeles.lean 70–80](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/AutomorphicForms/CuspidalBasics/FiniteAdeles.lean#L70-L80) and passes to matrix units.

[RestrictedTensorProducts](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/RestrictedTensorProducts) is by the anonymous authors of constantterm/gln, Apache 2.0. See GLN-LICENSE. Flath.lean collects the algebraic excerpts listed in [the file and line inventory](flath-audit.txt), including the entire proof bodies of `universal`, `density`, `dixmier`, `isotypic`, `asPure`, `build` and `asBijective`. Local changes concern imports, namespace, section boundaries, heartbeat budget and the conditional rewrite names recorded in that inventory.

FlathAssembly.lean adapts the reference vector argument of [Factorisation.lean, lines 153–174](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/RestrictedTensorProducts/Factorisation.lean#L153-L174) and the finite approximation argument in lines 56–83 and 189–206. The local code combines these proofs for arbitrary families of operators, permits the identity at inactive places and packages the result as a linear equivalence on the restricted space. The upstream factorisation theorem and method remain credited to gln.

ScalarODE.lean adapts the integrating factor argument from gln, Functoriality/Statements/AutomorphicForms/CentralCharacter/Schur.lean, lines 108–124. The group, Lie action and flow are specialized here.
