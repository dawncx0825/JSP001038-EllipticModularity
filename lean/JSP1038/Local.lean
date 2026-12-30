import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace JSP1038
noncomputable section
open Matrix
set_option maxHeartbeats 800000

theorem auxiliary {R : Type} [CommRing R] (v : Ideal R) (hv : v ≠ ⊤) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : R) ∉ v := by
  by_cases h : (2 : R) ∈ v
  · refine ⟨3, by decide, ?_⟩
    intro h3
    have h1 : (1 : R) ∈ v := by
      convert v.sub_mem h3 h using 1
      norm_num
    apply hv; apply top_unique; intro z _; simpa using v.smul_mem z h1
  · exact ⟨2, by decide, by simpa using h⟩

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
/-- The two isomorphisms are oriented as V → parameter and rec(Π) → parameter.
The third is the determinant-character twist on rec(Π). -/
theorem twist_transport {W : Type} (V P R T : W → M) (NV NP NR NT : M)
    (χ : W → ℂ) (X Y Z : GL (Fin 2) ℂ)
    (hx : NP * X.val = X.val * NV) (hx' : ∀ w, P w * X.val = X.val * V w)
    (hy : NP * Y.val = Y.val * NR) (hy' : ∀ w, P w * Y.val = Y.val * R w)
    (hz : NT * Z.val = Z.val * NR) (hz' : ∀ w, T w * Z.val = χ w • (Z.val * R w)) :
    ∃ B : GL (Fin 2) ℂ, NT * B.val = B.val * NV ∧
      ∀ w, T w * B.val = B.val * (χ w • V w) := by
  have inv (A D : M) (h : A * Y.val = Y.val * D) :
      D * (Y⁻¹).val = (Y⁻¹).val * A := by
    calc
      _ = (Y⁻¹).val * (Y.val * D) * (Y⁻¹).val := by rw [← mul_assoc, Units.inv_mul,one_mul]
      _ = _ := by rw [← h, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨Z * (Y⁻¹ * X),?_,fun w => ?_⟩
  · simp only [Units.val_mul]
    rw [← mul_assoc,hz,mul_assoc,← mul_assoc NR,inv NP NR hy,mul_assoc _ NP,hx]
    simp only [mul_assoc]
  · simp only [Units.val_mul]
    rw [← mul_assoc,hz' w,smul_mul_assoc,mul_assoc,← mul_assoc (R w),
      inv _ _ (hy' w),mul_assoc _ (P w),hx' w, mul_smul_comm]
    simp only [mul_assoc]

theorem half_norm (q : ℝ) (hq : 0 < q) :
    (q : ℂ) ^ (((-1 : ℤ) : ℂ) * (1 / 2 : ℂ)) = (Real.sqrt q : ℂ)⁻¹ := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq.le]
  push_cast
  rw [neg_one_mul, Complex.cpow_neg]

theorem satake (q : ℝ) (hq : 0 < q) (a x y : ℂ)
    (tr : x + y = a) (det : x*y = q) :
    let α := (Real.sqrt q : ℂ)⁻¹ * x
    let β := (Real.sqrt q : ℂ)⁻¹ * y
    (Real.sqrt q : ℂ) * (α + β) = a ∧ α * β = 1 := by
  have ne : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have sq : (Real.sqrt q : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt hq.le
  dsimp only
  constructor
  · rw [← mul_add, ← mul_assoc, mul_inv_cancel₀ ne, one_mul,tr]
  · rw [mul_mul_mul_comm,det,← sq,← pow_two,inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ne)]
end
end JSP1038
