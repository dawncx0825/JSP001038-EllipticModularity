import JSP1038.EndBounds

/-! Identify a truncated signed exterior pairing with the full L² norm
in the limit. No finiteness of the measure on the whole space is needed. -/
noncomputable section
namespace JSP1038.Cartan
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000
variable {I M : Type} [Fintype I] [LinearOrder I]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem parity_conj (S : Finset I) : parity S * conj (parity S) = 1 := by
  unfold parity
  rw [map_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_pow,map_neg,map_one,← mul_pow,neg_mul_neg,one_mul,one_pow]

structure MeasureModel (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  trunc : ℝ → Set Ω
  mono : Monotone trunc
  measurable : ∀ t, MeasurableSet (trunc t)
  exhaust : ⋃ t, trunc t = Set.univ
  coeff : M →ₗ[ℂ] (Ω → ℂ)
  square : ∀ m, MemLp (coeff m) 2 μ
  norm : ∀ m, ∫ z, conj (coeff m z) * coeff m z ∂μ = ⟪m,m⟫_ℂ

attribute [instance] MeasureModel.meas

namespace MeasureModel
variable (H : MeasureModel M)

def wedge (x y : F I M) (z : H.Ω) : ℂ :=
  ∑ S : Finset I, parity S * H.coeff (x S) z * conj (H.coeff (y Sᶜ) z)

def density (x : F I M) (z : H.Ω) : ℂ :=
  ∑ S : Finset I, conj (H.coeff (x S) z) * H.coeff (x S) z

theorem wedge_star (x : F I M) : H.wedge x (complement x) = H.density x := by
  funext z
  refine Finset.sum_congr rfl fun S _ => ?_
  change parity S * H.coeff (x S) z * conj (H.coeff (parity Sᶜᶜ • x Sᶜᶜ) z) = _
  rw [compl_compl,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,mul_mul_mul_comm,
    parity_conj,one_mul,mul_comm]

theorem square_integrable (m : M) :
    Integrable (fun z => conj (H.coeff m z) * H.coeff m z) H.μ :=
  (H.square m).star.integrable_mul (H.square m)

omit [LinearOrder I] in
theorem mass (x : F I M) :
    (∫ z, H.density x z ∂H.μ) = Frame.pair x x := by
  unfold density
  rw [integral_finsetSum _ (fun S _ => H.square_integrable (x S))]
  exact Finset.sum_congr rfl fun S _ => H.norm (x S)

theorem limit (x : F I M) (c : ℂ) :
    Tendsto (fun t => c * ∫ z in H.trunc t, H.wedge x (complement x) z ∂H.μ)
      atTop (𝓝 (c * Frame.pair x x)) := by
  rw [wedge_star,← H.mass x]
  have hi : Integrable (H.density x) H.μ :=
    integrable_finsetSum _ fun S _ => H.square_integrable (x S)
  have l := tendsto_setIntegral_of_monotone H.measurable H.mono hi.integrableOn
  rw [H.exhaust,setIntegral_univ] at l
  exact l.const_mul c
end MeasureModel
end JSP1038.Cartan
