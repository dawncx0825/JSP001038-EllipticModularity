import RealCompact

noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix ArchimedeanLanglandsParameter
set_option maxHeartbeats 5000000

theorem sqrt (x : ℝ) : (‖x‖ : ℂ) ^ ((1 : ℂ)/2) = Real.sqrt |x| := by
  rw [Real.norm_eq_abs,Real.sqrt_eq_rpow,Complex.ofReal_cpow (abs_nonneg _)]
  norm_num

theorem sgn {x : ℝ} (h : x ≠ 0) :
    (SignType.sign x : ℝ) = x / |x| := by
  rcases lt_or_gt_of_ne h with p|p
  · rw [_root_.sign_neg p,abs_of_neg p,div_neg,div_self h]
    simp
  · rw [_root_.sign_pos p,abs_of_pos p,div_self h]
    simp

theorem parity {x : ℝ} (h : x ≠ 0) (n : ℕ) :
    ((x/|x| : ℝ) : ℂ)^n = ((x/|x| : ℝ) : ℂ)^(n%2) := by
  have p : ((x/|x| : ℝ) : ℂ)^2 = 1 := by
    rcases lt_or_gt_of_ne h with q|q
    · rw [abs_of_neg q,div_neg,div_self h]; norm_num
    · rw [abs_of_pos q,div_self h]; norm_num
  conv_lhs => rw [← Nat.mod_add_div n 2,pow_add,pow_mul,p,one_pow,mul_one]

variable (b : GL (Fin 2) ℝ) (hb : b.val.BlockTriangular id)
include hb
theorem tri : b.val.det = b.val 0 0 * b.val 1 1 ∧ b.val 0 0 ≠ 0 ∧ b.val 1 1 ≠ 0 := by
  have d : b.val.det = b.val 0 0 * b.val 1 1 := by
    rw [det_fin_two,hb (i := 1) (j := 0) (by decide),mul_zero,sub_zero]
  exact ⟨d,mul_ne_zero_iff.mp (d ▸ b.det_ne_zero)⟩

theorem transform (e n : ℕ) (i : Bool) (g : GL (Fin 2) ℝ) :
    wave e i n (b*g) = (delta e b.val.det / (b.val 1 1 : ℂ)^2) * wave e i n g := by
  have row (j : Fin 2) : (b.val*g.val) 1 j = b.val 1 1 * g.val 1 j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,hb (i := 1) (j := 0) (by decide),zero_mul,zero_add]
  have hr : radius (b.val*g.val) = b.val 1 1^2 * radius g.val := by
    rw [radius_eq,radius_eq,row,row]; ring
  have hz : z i (b.val*g.val) = b.val 1 1 * z i g.val := by
    rw [z,z,row,row,Complex.ofReal_mul,Complex.ofReal_mul]; ring
  have ne : (b.val 1 1 : ℂ) ≠ 0 := by exact_mod_cast (tri b hb).2.2
  have he : z i (b.val*g.val)^2 / radius (b.val*g.val) = z i g.val^2 / radius g.val := by
    rw [hz,hr,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ ne)
  rw [wave,wave,term,term,Units.val_mul,he,hr,Complex.ofReal_mul,Complex.ofReal_pow,
    det_mul,delta_mul]
  ring

theorem factor (e : Fin 2 → ℕ) (par : e 0 % 2 = e 1 % 2) :
    (∏ i : Fin 2, realQuasiCharacter (e i) (![0,-1] i) (b.val i i) *
      (‖b.val i i‖ : ℂ) ^ (Module.finrank ℝ ℝ * (((2 : ℂ)-1)/2 - i.val))) =
    delta (e 0) b.val.det / (b.val 1 1 : ℂ)^2 := by
  obtain ⟨he,h0,h1⟩ := tri b hb
  simp only [Fin.prod_univ_two,realQuasiCharacter,Matrix.cons_val_zero,Matrix.cons_val_one,
    Module.finrank_self,Nat.cast_one,one_mul,Fin.val_zero,Fin.val_one,Nat.cast_zero,
    show ((2 : ℂ)-1)/2-0 = 1/2 by norm_num,show ((2 : ℂ)-1)/2-1 = -(1/2) by norm_num,
    Complex.cpow_zero,mul_one,Complex.cpow_neg,Complex.cpow_one,sqrt,he,delta_mul,
    sgn h0,sgn h1]
  have t : (Real.sqrt |b.val 1 1| : ℂ)^2 = Complex.ofReal |b.val 1 1| := by
    exact_mod_cast Real.sq_sqrt (abs_nonneg (b.val 1 1))
  have q : Complex.ofReal |b.val 1 1|^2 = (b.val 1 1 : ℂ)^2 := by exact_mod_cast sq_abs (b.val 1 1)
  have h : Complex.ofReal |b.val 1 1| ≠ 0 := by exact_mod_cast abs_ne_zero.mpr h1
  have ht : (Real.sqrt |b.val 1 1| : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos_of_pos (abs_pos.mpr h1)).ne'
  rw [delta,delta,parity h1 (e 1),parity h1 (e 0),par,← q]
  field_simp
  rw [t]

omit hb in
theorem principal (e : Fin 2 → ℕ) (par : e 0 % 2 = e 1 % 2) (i : Bool) (n : ℕ) :
    wave (e 0) i n ∈ principalSeries (fun a => realQuasiCharacter (e a) (![0,-1] a)) := by
  refine ⟨smooth _ _ _,finite _ _ _,?_⟩
  intro x g hx
  rw [transform x hx]
  exact congrArg (· * wave (e 0) i n g) (factor x hx e par).symm

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.principal
