import SiegelHit
import CuspParabolic

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram
def rootLog (A : Mat) := Real.log ‖A.det‖ - Real.log ‖form A 0 0‖

theorem form_right (A B : Mat) {r : ℝ} (p : 0 < r)
    (h : Bᴴ * B = (r^2 : ℂ) • (1 : Mat)) :
    form (A*B) = (r^2 : ℂ) • form A := by
  have n : (r^2 : ℂ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne')
  rw [mul_form,swap n h,Matrix.mul_smul,mul_one,Matrix.smul_mul,form]

theorem rootLog_right (A B : Mat) (a : A.det ≠ 0) {r : ℝ} (p : 0 < r)
    (h : Bᴴ * B = (r^2 : ℂ) • (1 : Mat)) : rootLog (A*B) = rootLog A := by
  rw [rootLog,rootLog,form_right _ _ p h,Matrix.smul_apply,smul_eq_mul,det_mul,
    norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le,gram_det B r h,
    Real.log_mul (norm_ne_zero_iff.mpr a) (pow_ne_zero _ p.ne'),
    Real.log_mul (pow_ne_zero _ p.ne') (norm_ne_zero_iff.mpr (pos00 a))]
  ring

theorem rootLog_left (A B : Mat) (a : A.det ≠ 0) (b : B.det ≠ 0) (h : A 0 1 = 0) :
    rootLog (A*B) = (Real.log ‖A 1 1‖ - Real.log ‖A 0 0‖) + rootLog B := by
  have u : A 0 0 ≠ 0 := fun e => a (by simp [det_fin_two,h,e])
  have v : A 1 1 ≠ 0 := fun e => a (by simp [det_fin_two,h,e])
  have e : form (A*B) 0 0 = A 0 0 * form B 0 0 * conj (A 0 0) := by
    rw [mul_form]
    simp [mul_apply,Fin.sum_univ_two,h]
  have f : A.det = A 0 0 * A 1 1 := by simp [det_fin_two,h]
  rw [rootLog,rootLog,det_mul,e,f]
  simp only [norm_mul,Complex.norm_conj]
  have n := norm_ne_zero_iff.mpr u
  have m := norm_ne_zero_iff.mpr v
  have k := norm_ne_zero_iff.mpr (pos00 b)
  rw [Real.log_mul (mul_ne_zero n m) (norm_ne_zero_iff.mpr b),Real.log_mul n m,
    Real.log_mul (mul_ne_zero n k) n,Real.log_mul n k]
  ring

end JSP1038.Siegel
#print axioms JSP1038.Siegel.rootLog_right
#print axioms JSP1038.Siegel.rootLog_left
