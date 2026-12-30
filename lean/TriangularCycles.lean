import TriangularPeriods
import JSP1038.AdelicForms

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Sections NumberField
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Gf K) V}
variable {n : ℕ} {U L : Level K} (o : Origin (archComplex w) π n)

def ClosedAtOrigin : Prop := ∀ v, ((archComplex w).d n).hom (o.ev v) = 0

theorem closed_level (c : ClosedAtOrigin o) (x : invariants π U) :
    (archComplex w).diff U (o.form U x) = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    change (archComplex w).delta U k (o.form U x k) = 0
    by_cases h : k = n
    · subst k
      exact Subtype.ext (Subtype.ext (funext fun y =>
        (congrArg ((archComplex w).d n).hom (o.eval U x y)).trans (c _)))
    · rw [o.degree U x k h,map_zero]

def closedLevel (c : ClosedAtOrigin o) (U : Level K) :
    invariants π U →ₗ[ℂ] (archComplex w).cycles U n :=
  (o.form U).codRestrict _ fun x => ⟨o.degree U x,closed_level o c x⟩

def periodMap (c : ClosedAtOrigin o) (B : Good U) :
    invariants π U →ₗ[ℂ] Period.complexDual (Period.H U n) :=
  (periods w B n).comp (closedLevel o c U)

theorem translate_period (c : ClosedAtOrigin o) (B : Good U) (D : Good L)
    (g : Gf K) (a : Fits U L g) (x : invariants π U) (z : Period.H L n) :
    periodMap o c D (shiftVector g a x) z =
      periodMap o c B x (Period.pushH n (rightMap g a) z) := by
  have e : closedLevel o c L (shiftVector g a x) =
      (archComplex w).shiftCycles g a n (closedLevel o c U x) :=
    Subtype.ext (o.translate U g a x).symm
  rw [periodMap,periodMap,LinearMap.comp_apply,LinearMap.comp_apply,e]
  exact periods_shift w B D g a _ _

def NoExact (U : Level K) : Prop :=
  ∀ x, o.form U x ∈ LinearMap.range ((archComplex w).diff U) → x = 0

theorem period_injective (c : ClosedAtOrigin o) (B : Good U) (p : NoExact o U) :
    Function.Injective (periodMap o c B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  exact p x (exact_of_vanishing w B (closedLevel o c U x) h)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.closed_level
#print axioms JSP1038.Flat.Triangle.translate_period
#print axioms JSP1038.Flat.Triangle.period_injective
