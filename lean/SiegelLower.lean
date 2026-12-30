import SiegelRows
import SiegelDiscrete

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def lowerBound (S : Set (AF K)) (C : ℝ) (g : RationalGroup K) : Prop :=
  algebraMap K (AF K) (g.val 1 0) ∈ S ∧ ∀ w : InfinitePlace K,
    ‖w.embedding (g.val 1 0)‖ ≤
      ‖w.embedding (line g 0)‖ * C + ‖w.embedding (g.val 1 1)‖ * C

theorem finite_lower {S : Set (AF K)} (hs : IsCompact S) (C : ℝ) (a d : K) :
    {g : RationalGroup K | line g 1 = 0 ∧ line g 0 = a ∧ g.val.det = d ∧
      lowerBound S C g}.Finite := by
  let b := d/a
  have diag (g : RationalGroup K) (z : line g 1 = 0) (k : line g 0 = a)
      (h : g.val.det = d) : g.val 1 1 = b := by
    have n : line g 0 ≠ 0 := by
      obtain ⟨j,hj⟩ := row_nonzero g
      fin_cases j
      · exact hj
      · exact (hj z).elim
    unfold b
    rw [← k,← h,det_fin_two,show g.val 0 1 = 0 from z,zero_mul,sub_zero]
    exact (mul_div_cancel_left₀ _ n).symm
  obtain ⟨M,k⟩ := (Set.finite_range (fun w : InfinitePlace K =>
    ‖w.embedding a‖ * C + ‖w.embedding b‖ * C)).bddAbove
  apply Set.Finite.of_injOn (f := fun g : RationalGroup K => g.val 1 0) _ _ (bounded_finite hs M)
  · rintro g ⟨z,e,h,r,s⟩
    refine ⟨r,fun w => (s w).trans ?_⟩
    rw [e,diag g z e h]
    exact k (Set.mem_range_self w)
  · rintro g ⟨z,e,h,_⟩ f ⟨y,l,m,_⟩ t
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact e.trans l.symm
    · exact z.trans y.symm
    · exact t
    · exact (diag g z e h).trans (diag f y l m).symm

end JSP1038.Siegel
#print axioms JSP1038.Siegel.finite_lower
