import FlatPull
import FlatConstants

noncomputable section
namespace JSP1038.Flat.Domain.Change
open Set Topology Filter
open scoped ContDiff Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {C : Domain E}
variable (T S R : Change C)

theorem pull_one (h : ∀ x ∈ C.U, T.f x = x) (a : C.forms n) : T.pull n a = a := by
  apply C.eq_inside
  intro x hx
  have e : T.f =ᶠ[𝓝 x] id := by
    filter_upwards [C.op.mem_nhds hx] with y hy
    exact h y hy
  rw [T.pull_eval _ hx,trans,e.fderiv_eq,h x hx,fderiv_id]
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem pull_mul (h : ∀ x ∈ C.U, R.f x = S.f (T.f x)) (a : C.forms n) :
    T.pull n (S.pull n a) = R.pull n a := by
  apply C.eq_inside
  intro x hx
  have e : R.f =ᶠ[𝓝 x] S.f ∘ T.f := by
    filter_upwards [C.op.mem_nhds hx] with y hy
    exact h y hy
  rw [T.pull_eval _ hx,R.pull_eval _ hx,trans,S.pull_eval _ (T.maps hx),trans,trans,
    h x hx,e.fderiv_eq,fderiv_comp x ((S.sm _ (T.maps hx)).differentiableAt (by simp))
      ((T.sm x hx).differentiableAt (by simp))]
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem pull_scalar (a : C.forms 0) {x : E} (hx : x ∈ C.U) :
    C.scalar (T.pull 0 a) x = C.scalar a (T.f x) := by
  rw [scalar,T.pull_eval _ hx,trans,scalar]
  exact congrArg (a.val (T.f x)) (Subsingleton.elim _ _)

end JSP1038.Flat.Domain.Change
#print axioms JSP1038.Flat.Domain.Change.pull_one
#print axioms JSP1038.Flat.Domain.Change.pull_mul
#print axioms JSP1038.Flat.Domain.Change.pull_scalar
