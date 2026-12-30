import ScalarODE
import RealLowest
import ComplexPrincipal

/-! The entire two principal series, including both complex inducing orders,
have the required central exponents. -/
noncomputable section
namespace JSP1038.Direct
open Matrix RamanujanSelberg ArchimedeanLanglandsParameter
set_option maxHeartbeats 6000000

theorem central_real {e : Fin 2 → ℕ} (p : e 0 % 2 = e 1 % 2) {f : Functions ℝ}
    (hf : f ∈ principalSeries (fun i => realQuasiCharacter (e i) (![0,-1] i))) :
    lie (.id _) 1 f = (-1 : ℂ) • f := by
  apply scalar_derivative
  intro g t
  change f (g * flow ℝ t) = _
  rw [flow_comm real_law,hf.2.2 _ _ (flow_tri real_law t)]
  simp only [Nat.cast_ofNat]
  rw [RealVector.factor _ (flow_tri real_law t) e p]
  have hd : (flow ℝ t).val.det = (Real.exp t)^2 := flow_det real_law t
  have he : (flow ℝ t).val 1 1 = Real.exp t := by
    rw [flow_val real_law,diagonal_apply_eq]
    rfl
  have pos := Real.exp_pos t
  have hn : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [RealVector.delta,hd,he,abs_of_pos (pow_pos pos _),div_self (pow_pos pos 2).ne',
    Real.sqrt_sq pos.le,Complex.ofReal_one,one_pow,one_mul,neg_one_mul,Complex.exp_neg,
    ← Complex.ofReal_exp]
  field_simp

theorem central_complex {l : Fin 2 → ℤ} (p : (l 0 = 1 ∧ l 1 = -1) ∨ (l 0 = -1 ∧ l 1 = 1))
    {f : Functions ℂ}
    (hf : f ∈ principalSeries (fun i => complexQuasiCharacter (l i) (-1/2))) :
    lie (.id _) 1 f = (-2 : ℂ) • f := by
  apply scalar_derivative
  intro g t
  change f (g * flow ℂ t) = _
  rw [flow_comm complex_law,hf.2.2 _ _ (flow_tri complex_law t)]
  change ComplexVector.factor l (flow ℂ t) * f g = _
  have hd : (flow ℂ t).val.det = (Real.exp t : ℂ)^2 := flow_det complex_law t
  have he : (flow ℂ t).val 1 1 = (Real.exp t : ℂ) := by
    rw [flow_val complex_law,diagonal_apply_eq]
    rfl
  have hn : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
  have hp : ComplexVector.phase (flow ℂ t).val = 1 := by
    rw [ComplexVector.phase,hd,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t),Complex.ofReal_pow,div_self (pow_ne_zero _ hn)]
  have h := ComplexVector.factors _ (flow_tri complex_law t)
  rw [hp,he] at h
  rw [neg_mul,Complex.exp_neg,two_mul,Complex.exp_add,← Complex.ofReal_exp,← sq]
  rcases p with u | u
  · have e : l = ![1,-1] := by funext i; fin_cases i; exact u.1; exact u.2
    rw [e,h.1,one_div]
  · have e : l = ![-1,1] := by funext i; fin_cases i; exact u.1; exact u.2
    rw [e,h.2,one_div]
    rw [star_inv₀,star_pow,show star (Real.exp t : ℂ) = (Real.exp t : ℂ) from Complex.conj_ofReal _]

end JSP1038.Direct
#print axioms JSP1038.Direct.central_real
#print axioms JSP1038.Direct.central_complex
