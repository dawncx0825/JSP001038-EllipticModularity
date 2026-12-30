import SiegelTilt
import SiegelDet

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem after_tilt {x y : Gi K} {a : InfinitePlace K → ℂ}
    {C t : ℝ} (c : 1 ≤ C) (p : 1 ≤ t) (b : shape C x) (h : balanced C 1 x)
    (s : ∀ v, ‖shear (evalArch v y)‖ ≤ C)
    (e : ∀ v, evalArch v y = tilt (a v) t * evalArch v x) :
    shape (4*C^2) y ∧ balanced (4*C^2) t y := by
  have d : C ≤ 4*C^2 := by nlinarith
  have ht : 0 < t := by linarith
  constructor
  · intro v
    refine ⟨fun j => ?_,fun i j => ?_,(s v).trans d⟩
    · rw [e,Matrix.mul_apply,Fin.sum_univ_two]
      simpa only [show tilt (a v) t 0 0 = 1 from rfl,show tilt (a v) t 0 1 = 0 from rfl,
        one_mul,zero_mul,add_zero] using ((b v).1 j).trans d
    have inv : evalArch v y⁻¹ = evalArch v x⁻¹ * untilt (a v) t := by
      have u : evalArch v y * (evalArch v x⁻¹ * untilt (a v) t) = 1 := by
        rw [e,← mul_assoc,mul_assoc (tilt _ _) (evalArch v x),← map_mul,
          mul_inv_cancel,map_one,mul_one,tilt_inverse _ p]
      calc
        _ = evalArch v y⁻¹ * (evalArch v y * (evalArch v x⁻¹ * untilt (a v) t)) :=
          by rw [u,mul_one]
        _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    have m := s v
    rw [e] at m
    rw [inv]
    exact (mat_est _ _ (show 0 ≤ C by linarith) i j ((b v).2.1 i)
      (fun l => untilt_bound (eval_det _ _) c p (b v).2.2 m l j)).trans_eq (by ring)
  · intro v
    obtain ⟨m,k⟩ := h v
    rw [mul_one] at m
    rw [e,det_mul,tilt_det,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    constructor
    · rw [mul_comm t]
      exact mul_le_mul_of_nonneg_right (m.trans d) ht.le
    · have i := k.trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))
      nlinarith

end JSP1038.Siegel
#print axioms JSP1038.Siegel.after_tilt
