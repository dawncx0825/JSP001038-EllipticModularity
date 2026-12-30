import CentralFlow

noncomputable section
namespace JSP1038.Direct
open Tangent Adelic Matrix NumberField
variable {K : Type} [Field K]

def pairing (X Y : Mat) : ℂ := (Yᴴ * X).trace / 2

theorem pairing_transport (g : Gi K) (h : atInfinity g) (w : InfinitePlace K)
    {X X' Y Y' : Mat} (p : evalArch w g * X = X' * evalArch w g)
    (q : evalArch w g * Y = Y' * evalArch w g) : pairing X' Y' = pairing X Y := by
  obtain ⟨r,hr,hg⟩ := h
  let A := evalArch w g
  let c : ℂ := r ^ 2
  have ca : Aᴴ * A = c • (1 : Mat) := (hg w).1
  have ac : A * Aᴴ = c • (1 : Mat) := by
    have t : A * evalArch w g⁻¹ = 1 := by
      rw [show A = evalArch w g from rfl,← map_mul,mul_inv_cancel,map_one]
    calc
      _ = A * Aᴴ * (A * evalArch w g⁻¹) := by rw [t,mul_one]
      _ = _ := by rw [← mul_assoc,mul_assoc A Aᴴ,ca,mul_smul_comm,mul_one,
        smul_mul_assoc,t]
  have e := congrArg (fun y : Mat => (yᴴ * (A * X)).trace) q
  change ((A * Y)ᴴ * (A * X)).trace = ((Y' * A)ᴴ * (A * X)).trace at e
  change A * X = X' * A at p
  have l : ((A * Y)ᴴ * (A * X)).trace = c * (Yᴴ * X).trace := by
    rw [conjTranspose_mul,← mul_assoc,mul_assoc Yᴴ,ca,mul_smul_comm,mul_one,
      smul_mul_assoc,trace_smul,smul_eq_mul]
  rw [l,p,conjTranspose_mul,← mul_assoc,mul_assoc Aᴴ,trace_mul_comm (Aᴴ * (Y'ᴴ * X')) A,← mul_assoc A Aᴴ,
    ac,smul_mul_assoc,one_mul,trace_smul,smul_eq_mul] at e
  unfold pairing
  rw [mul_left_cancel₀ (show c ≠ 0 from pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')) e]

end JSP1038.Direct
#print axioms JSP1038.Direct.pairing_transport
