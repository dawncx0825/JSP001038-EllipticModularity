import FlatForms

noncomputable section
namespace JSP1038.Flat
open VectorField
open scoped ContDiff Classical
variable {E G B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
set_option maxHeartbeats 2300000

theorem derivative_in_frame {n : ℕ} (hn : 0 < n) {η : E → Coeff E n} {x : E}
    (h : DifferentiableAt ℝ η x) (V : B → E → E)
    (a : ∀ b, DifferentiableAt ℝ (V b) x)
    (k : ∀ b c (u : Fin n → E), u ⟨0,hn⟩ = lieBracket ℝ (V b) (V c) x → η x u = 0)
    (s : Fin (n+1) → B) :
    extDeriv η x (fun i => V (s i) x) =
      ∑ i, (-1 : ℝ) ^ i.val • fderiv ℝ
        (fun z => η z (fun j => V (i.removeNth s j) z)) x (V (s i) x) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [extDeriv_apply_vectorField (V := fun i => V (s i)) h (fun i => a (s i))]
    suffices ∀ (i j : Fin (n+1)), η x (Matrix.vecCons
          (lieBracket ℝ (V (s i.castSucc)) (V (s j.succ)) x)
          (j.removeNth (i.castSucc.removeNth (fun l => V (s l) x)))) = 0 by
      simp only [this,smul_zero,Finset.sum_const_zero,sub_zero]
      apply Finset.sum_congr rfl
      intro i _
      simp [zsmul_eq_mul,Complex.real_smul,Fin.removeNth]
      rfl
    exact fun i j => k (s i.castSucc) (s j.succ) _ rfl

theorem chart_derivative {n : ℕ} (hn : 0 < n) {η : G → Coeff G n} {x : E}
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
  have q := derivative_in_frame hn d V a (fun b c u hu => by
    apply (η (p x)).map_coord_zero ⟨0,hn⟩
    exact (congrArg (fderiv ℝ p x) hu).trans (k b c)) s
  rw [e] at q
  exact q
end JSP1038.Flat
#print axioms JSP1038.Flat.chart_derivative
