import ComplexVector

/-! The inducing factors include the half modulus in gln's principalSeries. -/
noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent ArchimedeanLanglandsParameter
open scoped ContDiff
set_option maxHeartbeats 6000000

def factor (l : Fin 2 → ℤ) (b : GL (Fin 2) ℂ) : ℂ :=
  ∏ i : Fin 2, complexQuasiCharacter (l i) (-1/2) (b.val i i) *
    (‖b.val i i‖ : ℂ) ^ (Module.finrank ℝ ℂ * (((2 : ℂ)-1)/2 - i.val))

variable (b : GL (Fin 2) ℂ) (hb : b.val.BlockTriangular id)
include hb

theorem tri : b.val.det = b.val 0 0 * b.val 1 1 ∧ b.val 0 0 ≠ 0 ∧ b.val 1 1 ≠ 0 := by
  have d : b.val.det = b.val 0 0 * b.val 1 1 := by
    rw [det_fin_two,hb (i := 1) (j := 0) (by decide),mul_zero,sub_zero]
  exact ⟨d,mul_ne_zero_iff.mp (d ▸ b.det_ne_zero)⟩

theorem transform (g : GL (Fin 2) ℂ) (i : Fin 2) :
    poly i i (b*g).val = (phase b.val / (b.val 1 1)^2) * poly i i g.val := by
  have row (j : Fin 2) : (b.val*g.val) 1 j = b.val 1 1 * g.val 1 j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,hb (i := 1) (j := 0) (by decide),zero_mul,zero_add]
  have hr : radius (b.val*g.val) = (b.val 1 1 * star (b.val 1 1)) * radius g.val := by
    rw [radius_eq,radius_eq,row,row,star_mul,star_mul]
    ring
  have ne := (tri b hb).2.2
  have sn := star_ne_zero.mpr ne
  rw [poly,poly,Units.val_mul,phase_mul,row,hr,star_mul]
  field_simp

theorem factors :
    factor ![1,-1] b = phase b.val / (b.val 1 1)^2 ∧
    factor ![-1,1] b = star (phase b.val / (b.val 1 1)^2) := by
  obtain ⟨e,h0,h1⟩ := tri b hb
  have n0 : (‖b.val 0 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have n1 : (‖b.val 1 1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h1
  have norm (z : ℂ) (h : z ≠ 0) : star z = (‖z‖ : ℂ)^2 / z := by
    rw [eq_div_iff h,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  simp only [factor,Fin.prod_univ_two,complexQuasiCharacter,Complex.finrank_real_complex,
    Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    Matrix.cons_val_zero,Matrix.cons_val_one,_root_.zpow_one,_root_.zpow_neg_one,
    show (2 : ℂ) * ((2-1)/2-0) = 1 by norm_num,
    show (2 : ℂ) * ((2-1)/2-1) = -1 by norm_num,
    show (2 : ℂ) * (-1/2) = -1 by norm_num,Complex.cpow_one,Complex.cpow_neg_one,
    phase,e,norm_mul,Complex.ofReal_mul,star_div₀,star_mul,star_pow,show ∀ x : ℝ, star (x : ℂ) = (x : ℂ) by intro x; simp,
    norm _ h0,norm _ h1]
  constructor <;> field_simp

omit hb in
theorem member (θ : ℂ →+* ℂ) (ht : ContDiff ℝ ∞ θ) (i : Fin 2) (l : Fin 2 → ℤ)
    (eq : ∀ x : GL (Fin 2) ℂ, x.val.BlockTriangular id →
      factor l x = θ (phase x.val / (x.val 1 1)^2)) (c : ℂ) :
    c • vector θ i ∈ principalSeries (fun j => complexQuasiCharacter (l j) (-1/2)) := by
  refine ⟨smooth θ ht c i,finite θ c i,?_⟩
  intro x g hx
  change c * θ (poly i i (x*g).val) = factor l x * (c * θ (poly i i g.val))
  rw [transform x hx,eq x hx,map_mul,mul_left_comm]

omit hb in
theorem both (c : ℂ) :
    c • vector (RingHom.id ℂ) 1 ∈ principalSeries
      (fun j => complexQuasiCharacter (![1,-1] j) (-1/2)) ∧
    c • vector (starRingEnd ℂ) 0 ∈ principalSeries
      (fun j => complexQuasiCharacter (![-1,1] j) (-1/2)) :=
  ⟨member _ contDiff_id _ _ (fun x hx => (factors x hx).1) c,
    member _ Complex.conjCLE.contDiff _ _ (fun x hx => (factors x hx).2) c⟩

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.factors
#print axioms JSP1038.Direct.ComplexVector.both
