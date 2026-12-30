import CentralFlow

/-! Integrating the scalar Lie equation on an arbitrary group. Adapted
from constantterm/gln 9924a353, Functoriality/Statements/AutomorphicForms/
CentralCharacter/Schur.lean, Cen.ode (Apache-2.0). The group, Lie action,
smoothness hypothesis and flow here are different. -/
noncomputable section
namespace JSP1038.Direct
open Matrix RamanujanSelberg
set_option maxHeartbeats 4800000
variable {𝕜 H : Type} [RCLike 𝕜] [Group H]
variable (j : GL (Fin 2) 𝕜 →* H) (φ : H → ℂ) (c : ℂ)

theorem scalar_derivative (a : ∀ g t, φ (g * j (flow 𝕜 t)) = Complex.exp (c * t) * φ g) :
    lie j 1 φ = c • φ := by
  funext g
  change deriv (fun t : ℝ => φ (g * j (flow 𝕜 t))) 0 = c * φ g
  simp only [a]
  have u := (((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul c).cexp).mul_const (φ g)
  simpa using u.deriv

theorem scalar_integrate (h : ExpLaw 𝕜)
    (s : ∀ g, Differentiable ℝ (fun t : ℝ => φ (g * j (flow 𝕜 t))))
    (e : lie j 1 φ = c • φ) (g : H) (t : ℝ) :
    φ (g * j (flow 𝕜 t)) = Complex.exp (c * t) * φ g := by
  let f := fun u : ℝ => φ (g * j (flow 𝕜 u))
  have d (u : ℝ) : HasDerivAt f (c * f u) u := by
    have a := (s (g * j (flow 𝕜 u)) 0).hasDerivAt
    change HasDerivAt _ (lie j 1 φ (g * j (flow 𝕜 u))) 0 at a
    rw [e] at a
    have b := HasDerivAt.comp_sub_const (f := fun v => φ (g * j (flow 𝕜 u) * j (flow 𝕜 v))) u u
      (by rw [sub_self]; exact a)
    refine b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    simp only [f,mul_assoc,← map_mul,← flow_add h,add_sub_cancel]
  have d' (u : ℝ) : HasDerivAt (fun v : ℝ => Complex.exp (-c * v) * f v) 0 u := by
    have a := (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-c)).cexp).mul (d u)
    refine a.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_one]
    ring
  have a := is_const_of_deriv_eq_zero (fun u => (d' u).differentiableAt) (fun u => (d' u).deriv) t 0
  simp only [f,flow_zero h,map_one,mul_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at a
  rw [← a,← mul_assoc,← Complex.exp_add]
  simp

end JSP1038.Direct
#print axioms JSP1038.Direct.scalar_derivative
#print axioms JSP1038.Direct.scalar_integrate
