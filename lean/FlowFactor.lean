import CompactFactors
import CentralFlow

/-! Remove a common dilation, in the matrix coordinates of atInfinity. -/
noncomputable section
namespace JSP1038.Direct
open Tangent Adelic NumberField NumberField.InfinitePlace.Completion
open AutomorphicRepresentation Matrix Realization.Model
open scoped Classical
set_option maxHeartbeats 5300000
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem factor_at (g z : Gi K) (w : InfinitePlace K) (r : ℝ) (hr : 0 < r)
    (p : (evalArch w g)ᴴ * evalArch w g = (r : ℂ)^2 • (1 : Mat) ∧
      (w.IsReal → (evalArch w g).det = (r : ℂ)^2))
    (e : evalArch w z = (r : ℂ) • (1 : Mat)) : CompactAt (g * z⁻¹) w := by
  have nz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have inv : evalArch w z⁻¹ = (r : ℂ)⁻¹ • (1 : Mat) := by
    calc
      _ = ((r : ℂ)⁻¹ • (1 : Mat)) * evalArch w z * evalArch w z⁻¹ := by
        rw [e,smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ nz,one_smul,one_mul]
      _ = _ := by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  unfold CompactAt
  rw [map_mul,inv,Matrix.mul_smul,mul_one]
  constructor
  · rw [Matrix.conjTranspose_smul,star_inv₀,
      show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal _,smul_mul_assoc,Matrix.mul_smul,
      p.1,smul_smul,smul_smul,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 nz),one_smul]
  · intro hw
    rw [det_smul,p.2 hw,Fintype.card_fin,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 nz)]

end JSP1038.Direct
#print axioms JSP1038.Direct.factor_at
