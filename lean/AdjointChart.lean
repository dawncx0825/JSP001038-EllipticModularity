import ExteriorFrame

noncomputable section
namespace JSP1038.Flat
open VectorField
open scoped ContDiff Classical
variable {E G B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
set_option maxHeartbeats 2300000

theorem chart_all {n : ℕ} {η : G → Coeff G n} {x : E}
    {p : E → G} (hp : ContDiffAt ℝ ∞ p x) (h : DifferentiableAt ℝ η (p x))
    (V : B → E → E) (a : ∀ b, DifferentiableAt ℝ (V b) x)
    (k : ∀ b c, fderiv ℝ p x (lieBracket ℝ (V b) (V c) x) = 0)
    (s : Fin (n+1) → B) :
    extDeriv η (p x) (fun i => fderiv ℝ p x (V (s i) x)) =
      ∑ i, (-1 : ℝ) ^ i.val • fderiv ℝ
        (fun z => η (p z) (fun j => fderiv ℝ p z (V (i.removeNth s j) z))) x (V (s i) x) := by
  let W := fun z => (η (p z)).compContinuousLinearMap (fderiv ℝ p z)
  have d : DifferentiableAt ℝ W x :=
    (h.comp x (hp.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
      ((hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have e : extDeriv W x = (extDeriv η (p x)).compContinuousLinearMap (fderiv ℝ p x) :=
    extDeriv_pullback h hp (by simp)
  by_cases hn : 0 < n
  · exact chart_derivative hn hp h V a k s
  have z : n = 0 := by omega
  subst n
  have q := extDeriv_apply d (fun i => V (s i) x)
  rw [e] at q
  refine q.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (fun r => W r (i.removeNth (fun j => V (s j) x))) =
      (fun r => η (p r) (fun j => fderiv ℝ p r (V (i.removeNth s j) r))) := by
    funext r
    exact congrArg (η (p r)) (Subsingleton.elim _ _)
  rw [eq]
  simp

end JSP1038.Flat
#print axioms JSP1038.Flat.chart_all
