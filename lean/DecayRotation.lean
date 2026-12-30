import DecayCenter

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]


variable {C t : ℝ} {x b : Gi K}

def enlarged (C : ℝ) := 2*C + 2*C^2

theorem enlarged_pos (p : 0 < C) : 0 < enlarged C := by unfold enlarged; positivity

omit [NumberField K] in
theorem det_lower (s : shape C x) (v : InfinitePlace K) :
    1 ≤ 2*C^2 * ‖(evalArch v x).det‖ := by
  have a := (s v).2.1
  have l (i j k d) : ‖evalArch v x⁻¹ i j * evalArch v x⁻¹ k d‖ ≤ C*C := by
    rw [norm_mul]
    exact mul_le_mul (a i j) (a k d) (norm_nonneg _) ((norm_nonneg _).trans (a i j))
  have q : ‖(evalArch v x⁻¹).det‖ ≤ 2*C^2 := by
    rw [det_fin_two]
    exact (norm_sub_le _ _).trans ((add_le_add (l 0 0 1 1) (l 0 1 1 0)).trans_eq (by ring))
  have m := mul_le_mul_of_nonneg_right q (norm_nonneg (evalArch v x).det)
  rwa [← norm_mul,← det_mul,← map_mul,inv_mul_cancel,map_one,det_one,norm_one] at m

omit [NumberField K] in
theorem rotate_bounds (p : 0 < C) (s : shape C x) (h : balanced C t x)
    (a : scales 1 b) : shape (enlarged C) (x*b) ∧ balanced (enlarged C) (max 1 t) (x*b) := by
  have k : 2*C ≤ enlarged C := le_add_of_nonneg_right (by positivity)
  have j : C ≤ enlarged C := by linarith
  have i : scales 1 b⁻¹ := by simpa only [inv_one] using inverse_scale one_pos a
  constructor
  · intro v
    rw [map_mul,_root_.mul_inv_rev,map_mul,shear_right _ _ one_pos (a v)]
    refine ⟨fun l => ?_,fun m l => ?_,(s v).2.2.trans j⟩
    · exact (mat_est _ _ p.le 0 l (s v).1 (fun m => column_bound _ one_pos (a v) m l)).trans
        (by simpa only [mul_one] using k)
    · exact (mat_est _ _ zero_le_one m l (fun d => column_bound _ one_pos (i v) m d)
        (fun d => (s v).2.1 d l)).trans (by simpa only [mul_one] using k)
  · intro v
    rw [map_mul,det_mul,norm_mul,gram_det _ _ (a v),one_pow,mul_one]
    refine ⟨(h v).1.trans ?_,max_le ?_ ((h v).2.trans (mul_le_mul_of_nonneg_right j
      (norm_nonneg _)))⟩
    · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) p.le).trans
        (mul_le_mul_of_nonneg_right j (le_max_of_le_left zero_le_one))
    · exact (det_lower s v).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.det_lower
#print axioms JSP1038.Siegel.rotate_bounds
