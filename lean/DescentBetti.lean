import DescentTests
import DescentCohomology
import DescentHomology

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

def FiniteWindow (U : Level K) := ∃ W : Cutoff U, RegularCut w W ∧ BoundedOverlap W

theorem betti_finite (B : Good U) (h : FiniteWindow w U) (n : ℕ) :
    FiniteDimensional ℚ (Period.H U n) := by
  obtain ⟨W,r,b⟩ := h
  let : FiniteDimensional ℂ (groupCohomology (cover B).resolutionC.M n) :=
    finite_cohomology (windows w r B) (overlap_tests w r B b) n
  exact finite_homology (cover B) n

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.betti_finite
