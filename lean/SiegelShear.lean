import JSP1038.Gram

noncomputable section
namespace JSP1038.Siegel
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def shear (A : Mat) := form A 1 0 / form A 0 0

theorem pos00 {A : Mat} (h : A.det ≠ 0) : form A 0 0 ≠ 0 := by
  rw [← len_sq]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (len_pos h).ne')

theorem shear_right (A B : Mat) {r : ℝ} (p : 0 < r)
    (h : Bᴴ * B = (r^2 : ℂ) • (1 : Mat)) : shear (A * B) = shear A := by
  have n : (r^2 : ℂ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne')
  rw [shear,shear,mul_form,swap n h,Matrix.mul_smul,mul_one,Matrix.smul_mul,← form,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ n]

theorem shear_lower (A B : Mat) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (z : A 0 1 = 0) : A 1 0 = A 0 0 * shear (A * B) - A 1 1 * shear B := by
  have a : A 0 0 ≠ 0 := fun k => ha (by simp [det_fin_two,z,k])
  have c : conj (A 0 0) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr a
  have b := pos00 hb
  rw [shear,shear,mul_form]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,z,
    zero_mul,map_zero,mul_zero,add_zero]
  field_simp
  ring

theorem column_bound (A : Mat) {r : ℝ} (p : 0 < r)
    (h : Aᴴ * A = (r^2 : ℂ) • (1 : Mat)) (i j : Fin 2) : ‖A i j‖ ≤ r := by
  have a := congrArg (fun m : Mat => m j j) h
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
    Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at a
  rw [mul_comm ((starRingEnd ℂ) (A 0 j)),mul_comm ((starRingEnd ℂ) (A 1 j)),
    Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at a
  have s : ‖A 0 j‖ ^ 2 + ‖A 1 j‖ ^ 2 = r^2 := by exact_mod_cast a
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
    nlinarith [sq_nonneg ‖A 0 j‖,sq_nonneg ‖A 1 j‖]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.shear_right
#print axioms JSP1038.Siegel.shear_lower
#print axioms JSP1038.Siegel.column_bound
