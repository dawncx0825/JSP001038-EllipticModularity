import SiegelCover
import DescentSmall

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open Flat.Triangle

theorem finite_homology (U : Level K) (B : Good U) (n : ℕ) :
    FiniteDimensional ℚ (Period.H U n) := by
  obtain ⟨D⟩ := exists_region U
  exact finite_of_region (Classical.arbitrary (InfinitePlace K)) B D n

theorem betti (U : Level K) (h : small U) (n : ℕ) :
    FiniteDimensional ℚ (Period.H U n) :=
  finite_homology U (baseGood (FiniteTensor.maximal K) U h) n

end JSP1038.Siegel
#print axioms JSP1038.Siegel.finite_homology
#print axioms JSP1038.Siegel.betti
