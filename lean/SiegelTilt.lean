import SiegelArch

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def tilt (a : ℂ) (t : ℝ) : Mat := !![1,0;a,(t : ℂ)]
def untilt (a : ℂ) (t : ℝ) : Mat := !![1,0;-a/(t:ℂ),(t:ℂ)⁻¹]

theorem tilt_det (a : ℂ) (t : ℝ) : (tilt a t).det = (t : ℂ) := by simp [tilt,det_fin_two]

theorem tilt_inverse (a : ℂ) {t : ℝ} (p : 1 ≤ t) :
    tilt a t * untilt a t = 1 := by
  have q : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  ext i j
  simp only [tilt,untilt,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [q]
  field_simp
  ring

theorem untilt_bound {C t : ℝ} {a : ℂ} {Z : Mat} (d : Z.det ≠ 0)
    (c : 1 ≤ C) (p : 1 ≤ t) (h : ‖shear Z‖ ≤ C) (k : ‖shear (tilt a t * Z)‖ ≤ C)
    (i j : Fin 2) : ‖untilt a t i j‖ ≤ 2*C := by
  have pos : 0 < t := by linarith
  have e : (tilt a t).det ≠ 0 := by rw [tilt_det]; exact Complex.ofReal_ne_zero.mpr pos.ne'
  have m : a = 1 * shear (tilt a t * Z) - (t : ℂ) * shear Z :=
    shear_lower _ _ e d rfl
  have l : ‖a‖ ≤ 2*C*t := by
    rw [one_mul] at m
    have v := norm_sub_le (shear (tilt a t * Z)) ((t : ℂ) * shear Z)
    rw [← m,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] at v
    nlinarith
  have u : ‖-a / (t : ℂ)‖ ≤ 2*C := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact (div_le_iff₀ pos).mpr l
  have v : ‖(t : ℂ)⁻¹‖ ≤ 2*C := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact (inv_le_one_of_one_le₀ p).trans (by linarith)
  fin_cases i <;> fin_cases j
  · change ‖(1 : ℂ)‖ ≤ _
    rw [norm_one]; linarith
  · change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; linarith
  · exact u
  · exact v

end JSP1038.Siegel
#print axioms JSP1038.Siegel.tilt_inverse
#print axioms JSP1038.Siegel.untilt_bound
