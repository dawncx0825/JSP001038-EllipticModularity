# Source companion for JSP-001038

Open [Proofs.html](Proofs.html) locally. It follows the [paper](../Modularity.pdf) section by section. Green passages give the cited lines with the rest of the original module available in the same row. Grey passages show definition ranges from Challenge.lean for comparison only. No part of that challenge file serves as a proof.

[selection.zip](selection.zip) contains 46 unchanged Lean files from [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), the upstream README and the Apache 2.0 license. This selection is for reading. It needs the much larger project for its imports. The authors of gln retain credit for these files and arguments. The companion adds navigation, highlighting and explanatory material.

## Reading order

| Paper | Argument in the source | What to verify |
| --- | --- | --- |
| §§2–3 | AbelianVarieties/Modularity/Steps and WeilPolynomialFamily, AutomorphicToGalois/Main, Descent/GaloisCuspFormOfTrace and Descent/Main | The inverse in the good polynomial, cofinite quantifiers, integral weight, irreducible trace, rank, and untwisting exponent |
| §§3–4 | PureFrobeniusSystem, IsobaricReciprocity/Assembly, LocalGlobalCompatibility/Main, HasseWeilTransport/Assembly | One cusp object across all primes, cancellation of the three shifts, singleton transport |
| §§5–7 | ReciprocityModels/Hypotheses, LocalLanglands/Main, WeilDeligne/LocalGlobalCompatibility | One system of local data. The frame argument applies to an actual pair. The paper proves the needed rank-two injectivity after Frobenius semisimplification |
| §§8–10 | HodgeTateWeights, HodgeTypes, RestrictedTensorProducts/Main and Factorisation | Check both angular characters and local occurrence. The paper supplies the growth, central action and factorization arguments for the actual function module |
| §§11–12 | No gln theorem is invoked for the singular cohomology injection | Check the Casimir calculation, compact types, diagonal center, decay on the ends, Stokes pairing and pullback on all levels |
| §13 | ConditionalReciprocity, BaseHypothesesProof, Transfers/EveryField, MainTheorems/Reciprocity, CombinedTheorems | The intermediate theorems take hypotheses. Follow their instantiations before using the conclusions |

## Reproduction

The local file `gln-9924a353.zip` is a full Git archive, excluded from version control because of its size. In a new checkout, from this directory use a fresh scratch directory for the bare clone.

```sh
rev=9924a353b78b2920c20fdf585ae0e302d6206451
git init --bare gln.git
git --git-dir=gln.git fetch --depth=1 https://github.com/constantterm/gln.git "$rev"
git --git-dir=gln.git archive --format=zip -1 -o gln-9924a353.zip "$rev"
python3 verify.py
python3 index.py
```

The first script uses the Python standard library. It recomputes the Git tree, checks the stored commit object, compares every selection file and reports textual import reachability. The second uses pypdf, compares the PDF line references against the Typst source and the archives and regenerates the offline index. See [archive log](../../logs/upstream-check.txt) and [paper log](../../logs/paper-check.txt). These checks do not elaborate Lean, replay a kernel export or verify any mathematical implication.
