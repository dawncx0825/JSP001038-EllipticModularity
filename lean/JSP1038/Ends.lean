import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The primitive on a cusp. E may carry a C¹ norm on sections, F a C⁰ norm.
This uses a bounded section differential E → F, not an endomorphism of C⁰. -/
noncomputable section
namespace JSP1038.Ends
open MeasureTheory Filter Set
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def primitive (f : ℝ → E) (t : ℝ) := -(∫ s in Ioi t, f s)

theorem radial {f : ℝ → E} (hc : Continuous f) (hi : ∀ t, IntegrableOn f (Ioi t))
    (t : ℝ) : HasDerivAt (primitive f) (f t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable t t) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have e : primitive f = fun u => (∫ s in t..u, f s) - ∫ s in Ioi t, f s := by
    funext u
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi t) (hi u),sub_right_comm,sub_self,zero_sub]
    rfl
  rw [e]
  exact h.sub_const _

theorem tangential (D : E →L[ℝ] F) {f : ℝ → E} {g : ℝ → F} {t : ℝ}
    (hi : IntegrableOn f (Ioi t)) (hd : ∀ u ∈ Ici t, HasDerivAt g (D (f u)) u)
    (hz : Tendsto g atTop (𝓝 0)) : D (primitive f t) = g t := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (D.integrable_comp hi) hz
  rw [primitive,map_neg,← D.integral_comp_comm hi,h,zero_sub,neg_neg]

omit [CompleteSpace E] in
theorem decay (f : ℝ → E) : Tendsto (primitive f) atTop (𝓝 0) := by
  have h : Tendsto (fun t => ∫ s in Ioi t, f s) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  simpa only [neg_zero] using! h.neg

theorem corrected (D : E →L[ℝ] F) (f : ℝ → E) (g : ℝ → F)
    (η : ℝ → ℝ) (hc : Continuous f) (hi : ∀ t, IntegrableOn f (Ioi t))
    (hd : ∀ᶠ t in atTop, HasDerivAt g (D (f t)) t) (hz : Tendsto g atTop (𝓝 0))
    (hη : ∀ᶠ t in atTop, η t = 1) :
    ∀ᶠ t in atTop, f t - deriv (fun u => η u • primitive f u) t = 0 ∧
      g t - D (η t • primitive f t) = 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and hη)
  filter_upwards [eventually_gt_atTop T] with t ht
  have e : (fun u => η u • primitive f u) =ᶠ[𝓝 t] primitive f := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp [(hT u hu.le).2]
  rw [e.deriv_eq,(radial hc hi t).deriv,(hT t ht.le).2,one_smul,sub_self,
    tangential D (hi t) (fun u hu => (hT u (ht.le.trans hu)).1) hz,sub_self]
  exact ⟨rfl,rfl⟩
end JSP1038.Ends
