import CrossFlow

/-! First jets of the determinant-one flows at the identity. -/
noncomputable section
namespace JSP1038.Direct
open Matrix
set_option maxHeartbeats 3800000

theorem mid_zero : mid 0 = 1 := by norm_num [mid]
theorem gap_zero : gap 0 = 0 := by norm_num [gap]

theorem dmid : HasDerivAt mid 0 0 := by
  have h := ((Real.hasDerivAt_exp 0).add (hasDerivAt_id' (0 : ℝ)).neg.exp).div_const 2
  refine h.congr_deriv ?_
  norm_num

theorem dgap : HasDerivAt gap 1 0 := by
  have h := ((Real.hasDerivAt_exp 0).sub (hasDerivAt_id' (0 : ℝ)).neg.exp).div_const 2
  refine h.congr_deriv ?_
  norm_num

theorem hyper_identity (t : ℝ) : mid t ^ 2 - gap t ^ 2 = 1 := by
  unfold mid gap
  have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination e

variable {𝕜 : Type} [RCLike 𝕜]

theorem hyper_zero (u v : 𝕜) : hyper u v 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hyper,mid_zero,gap_zero]

theorem hyper_det {u v : 𝕜} (p : u*v = 1) (t : ℝ) : (hyper u v t).det = 1 := by
  have a : (mid t : 𝕜)^2 - (gap t : 𝕜)^2 = 1 := by
    have h := congrArg (algebraMap ℝ 𝕜) (hyper_identity t)
    rw [map_sub,map_pow,map_pow,map_one] at h
    exact h
  rw [det_fin_two]
  change (mid t : 𝕜) * mid t - u * (gap t : 𝕜) * (v * (gap t : 𝕜)) = 1
  linear_combination a - (gap t : 𝕜)^2 * p

end JSP1038.Direct
#print axioms JSP1038.Direct.dmid
#print axioms JSP1038.Direct.dgap
#print axioms JSP1038.Direct.hyper_det
