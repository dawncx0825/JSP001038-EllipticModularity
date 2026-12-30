import SectionPeriods
import TriangularCutoff

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Sections NumberField
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U L : Level K} (B : Good U) {n : ℕ}

def periods (n : ℕ) : (archComplex w).cycles U n →ₗ[ℂ] Period.complexDual (Period.H U n) :=
  (archComplex w).periods B (averages w B) n

theorem exact_of_vanishing (x : (archComplex w).cycles U n) (h : periods w B n x = 0) :
    x.val ∈ LinearMap.range ((archComplex w).diff U) :=
  (archComplex w).exact_of_vanishing B (averages w B) x h

theorem periods_shift (D : Good L) (g : Gf K) (a : Fits U L g)
    (x : (archComplex w).cycles U n) (z : Period.H L n) :
    periods w D n ((archComplex w).shiftCycles g a n x) z =
      periods w B n x (Period.pushH n (rightMap g a) z) :=
  (archComplex w).periods_shift B (averages w B) D (averages w D) g a x z

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.periods
#print axioms JSP1038.Flat.Triangle.exact_of_vanishing
#print axioms JSP1038.Flat.Triangle.periods_shift
