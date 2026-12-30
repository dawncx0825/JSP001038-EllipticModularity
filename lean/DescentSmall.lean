import DescentPartition
import DescentTower
import TriangularClasses

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

include w in
theorem finite_small (C : Region (FiniteTensor.maximal K)) (h : small U) (n : ℕ) :
    FiniteDimensional ℚ (Period.H U n) := by
  have l : U.val ≤ (Adelic.shrink (FiniteTensor.maximal K)).val := h
  obtain ⟨D⟩ := C.lift_region (L := U) (l.trans (Adelic.shrink_le _))
  exact finite_of_region w (baseGood (FiniteTensor.maximal K) U h) D n

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.finite_small
