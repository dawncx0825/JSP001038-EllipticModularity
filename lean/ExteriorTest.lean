import ExteriorFrame

noncomputable section
namespace JSP1038.Flat
open VectorField
open scoped ContDiff Classical
variable {E G B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
set_option maxHeartbeats 2300000

theorem exterior_detect {n : ℕ} {a : Coeff G n} {v : B → G}
    (g : Submodule.span ℝ (Set.range v) = ⊤)
    (h : ∀ s : Fin n → B, a (v ∘ s) = 0) : a = 0 := by
  have e : a.toMultilinearMap = 0 :=
    MultilinearMap.ext_of_span_eq_top (γ := fun _ => B) (g := fun {_} => v)
      (fun _ => g) h
  exact ContinuousAlternatingMap.ext fun u => DFunLike.congr_fun e u

theorem chart_closed {n : ℕ} (hn : 0 < n) {η : G → Coeff G n} {x : E}
    {p : E → G} (hp : ContDiffAt ℝ ∞ p x) (h : DifferentiableAt ℝ η (p x))
    (V : B → E → E) (a : ∀ b, DifferentiableAt ℝ (V b) x)
    (k : ∀ b c, fderiv ℝ p x (lieBracket ℝ (V b) (V c) x) = 0)
    (g : Submodule.span ℝ (Set.range fun b => fderiv ℝ p x (V b x)) = ⊤)
    (c : B → ℝ → E) (hc : ∀ b, c b 0 = x) (dc : ∀ b, HasDerivAt (c b) (V b x) 0)
    (z : ∀ s : Fin (n+1) → B, ∑ i, (-1 : ℝ) ^ i.val • deriv (fun t =>
        η (p (c (s i) t)) (fun j => fderiv ℝ p (c (s i) t)
          (V (i.removeNth s j) (c (s i) t)))) 0 = 0) :
    extDeriv η (p x) = 0 := by
  apply exterior_detect g
  intro s
  refine (chart_derivative hn hp h V a k s).trans ?_
  refine Eq.trans ?_ (z s)
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (_ • ·)
  let u (j : Fin n) (r : E) := fderiv ℝ p r (V (i.removeNth s j) r)
  let F := fun r => η (p r) (fun j => u j r)
  have d : DifferentiableAt ℝ F x :=
    (h.comp x (hp.differentiableAt (by simp))).continuousAlternatingMap_apply
      (g := u) (fun j =>
        ((hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply (a _))
  have hd : HasFDerivAt F (fderiv ℝ F x) (c (s i) 0) := by rw [hc]; exact d.hasFDerivAt
  exact (hd.comp_hasDerivAt 0 (dc (s i))).deriv.symm

end JSP1038.Flat
#print axioms JSP1038.Flat.chart_closed
