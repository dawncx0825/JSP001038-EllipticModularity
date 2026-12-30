import RealLie

/-! The zero mode has a periodic primitive on every translated circle.
For the odd frequencies use the half-period of the original function. -/
noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix Real MeasureTheory
set_option maxHeartbeats 5200000

def osc (a b : ℂ) (t : ℝ) : ℂ := a * Real.cos t - b * Real.sin t
def vel (a b : ℂ) (t : ℝ) : ℂ := a * (-Real.sin t : ℝ) - b * Real.cos t

theorem osc_deriv (a b : ℂ) (t : ℝ) : HasDerivAt (osc a b) (vel a b t) t :=
  ((Real.hasDerivAt_cos t).ofReal_comp.const_mul a).sub
    ((Real.hasDerivAt_sin t).ofReal_comp.const_mul b)

theorem ratio (a b c d : ℂ) (t : ℝ) (ht : osc c d t ≠ 0) :
    HasDerivAt (fun u => osc a b u / osc c d u) ((a*d-b*c) / osc c d t ^ 2) t := by
  have e : vel a b t * osc c d t - osc a b t * vel c d t = a*d-b*c := by
    have w : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq t
    simp only [vel,osc,Complex.ofReal_neg]
    linear_combination (a*d-b*c) * w
  rw [← e]
  exact (osc_deriv a b t).div (osc_deriv c d t) ht

theorem primitive (a b c d D : ℂ) (hn : a*d-b*c ≠ 0) (n : ℕ)
    (t : ℝ) (ht : osc c d t ≠ 0) :
    HasDerivAt (fun u => D / (((n : ℂ)+1)*(a*d-b*c)) *
      (osc a b u / osc c d u)^(n+1))
      (D * osc a b t ^ n / osc c d t ^ (n+2)) t := by
  have e := ((ratio a b c d t ht).pow (n+1)).const_mul (D / (((n : ℂ)+1)*(a*d-b*c)))
  convert e using 1
  have hn' : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,div_pow]
  field_simp
  ring

theorem anti_integral (f : ℝ → ℂ) (hc : Continuous f) (h : ∀ t, f (t+π) = -f t) :
    (∫ t in (0 : ℝ)..2*π, f t) = 0 := by
  have e := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := π) f π
  simp only [h,zero_add,intervalIntegral.integral_neg] at e
  rw [two_mul,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (π+π)),← e,add_neg_cancel]

theorem low (a b c d D : ℂ) (hn : a*d-b*c ≠ 0) (n : ℕ)
    (hz : ∀ t, osc c d t ≠ 0) (m : ℤ) (hm : |m| ≤ 1) :
    (∫ t in (0 : ℝ)..2*π, D * osc a b t ^ n / osc c d t ^ (n+2) *
      Complex.exp (-(m * t * Complex.I))) = 0 := by
  have con (p q : ℂ) : Continuous (osc p q) :=
    continuous_iff_continuousAt.mpr fun t => (osc_deriv p q t).continuousAt
  have h : Continuous (fun t => D * osc a b t ^ n / osc c d t ^ (n+2)) :=
    (continuous_const.mul ((con a b).pow n)).div ((con c d).pow (n+2))
      (fun t => pow_ne_zero _ (hz t))
  by_cases z : m = 0
  · subst m
    simp only [Int.cast_zero,zero_mul,neg_zero,Complex.exp_zero,mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => primitive a b c d D hn n t (hz t)) (h.intervalIntegrable _ _)]
    simp [osc]
  have s (p q : ℂ) (t : ℝ) : osc p q (t+π) = -osc p q t := by
    simp only [osc,Real.cos_add_pi,Real.sin_add_pi,Complex.ofReal_neg]
    ring
  apply anti_integral
  · exact h.mul (by fun_prop)
  intro t
  have ep : Complex.exp (-(m * (π : ℂ) * Complex.I)) = -1 := by
    rw [abs_le] at hm
    rcases (show m = -1 ∨ m = 1 by omega) with rfl|rfl <;>
      norm_num [Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]
  have de : -((m : ℂ) * ((t+π : ℝ) : ℂ) * Complex.I) =
      -(m * (t : ℂ) * Complex.I) + -(m * (π : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add]; ring
  rw [de,Complex.exp_add,ep,s,s,pow_add,pow_add (osc c d t),neg_sq,neg_pow (osc a b t),neg_pow (osc c d t)]
  have nz : (-1 : ℂ)^n ≠ 0 := by simp
  rw [mul_left_comm D, mul_assoc ((-1 : ℂ)^n) (osc c d t ^ n), mul_div_mul_left _ _ nz]
  ring

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.low
