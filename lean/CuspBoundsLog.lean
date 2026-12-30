import CuspRoot

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram

theorem len_real (A : Mat) : ‖form A 0 0‖ = len A ^ 2 := by
  rw [← len_sq,norm_pow,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ len A from Real.sqrt_nonneg _)]

theorem len_components (A : Mat) : len A ^ 2 = ‖A 0 0‖^2 + ‖A 0 1‖^2 := by
  rw [len,Gram.diag,Complex.ofReal_re,Real.sq_sqrt (by positivity)]

omit [NumberField K] in
theorem size_control {x : Gi K} {C : ℝ} (c : 0 < C) (s : shape C x) (v : InfinitePlace K) :
    (2*C)⁻¹ ≤ len (evalArch v x) ∧ len (evalArch v x) ≤ 2*C := by
  let A := evalArch v x
  have a := len_pos (eval_det v x)
  have b := len_components (evalArch v x)
  have m (j : Fin 2) : ‖A 0 j‖ ≤ len A := by
    dsimp [A]
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
      nlinarith [sq_nonneg ‖evalArch v x 0 0‖,sq_nonneg ‖evalArch v x 0 1‖]
  have t := mat_est A (evalArch v x⁻¹) a.le 0 0 m (fun j => (s v).2.1 j 0)
  rw [show A * evalArch v x⁻¹ = 1 by unfold A; rw [← map_mul,mul_inv_cancel,map_one],
    Matrix.one_apply_eq,norm_one] at t
  refine ⟨(inv_le_iff_one_le_mul₀ (by positivity)).mpr (t.trans_eq (by ring)),?_⟩
  have u (j) := pow_le_pow_left₀ (norm_nonneg _) ((s v).1 j) 2
  nlinarith [u 0,u 1]

omit [NumberField K] in
theorem log_size {x : Gi K} {C : ℝ} (c : 0 < C) (s : shape C x) (v : InfinitePlace K) :
    |Real.log (len (evalArch v x))| ≤ Real.log (2*C) := by
  obtain ⟨h,k⟩ := size_control c s v
  exact abs_le.mpr ⟨(Real.log_inv _).symm.le.trans (Real.log_le_log (by positivity) h),
    Real.log_le_log (len_pos (eval_det _ _)) k⟩

omit [NumberField K] in
theorem log_det {x : Gi K} {C t : ℝ} (c : 0 < C) (p : 0 < t)
    (b : balanced C t x) (v : InfinitePlace K) :
    |Real.log ‖(evalArch v x).det‖ - Real.log t| ≤ Real.log C := by
  have q := norm_pos_iff.mpr (eval_det v x)
  have h := Real.log_le_log q (b v).1
  have l := Real.log_le_log p (b v).2
  rw [Real.log_mul c.ne' p.ne'] at h
  rw [Real.log_mul c.ne' q.ne'] at l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [NumberField K] in
theorem rootLog_bound {x : Gi K} {C t : ℝ} (c : 0 < C) (p : 0 < t)
    (s : shape C x) (b : balanced C t x) (v : InfinitePlace K) :
    |rootLog (evalArch v x) - Real.log t| ≤ Real.log C + 2 * Real.log (2*C) := by
  rw [rootLog,len_real,Real.log_pow,Nat.cast_ofNat,sub_right_comm]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact add_le_add (log_det c p b v) (mul_le_mul_of_nonneg_left (log_size c s v) (by norm_num))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.size_control
#print axioms JSP1038.Siegel.log_size
#print axioms JSP1038.Siegel.log_det
#print axioms JSP1038.Siegel.rootLog_bound
