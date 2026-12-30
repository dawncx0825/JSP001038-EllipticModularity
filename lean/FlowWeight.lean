import CentralFlow

noncomputable section
namespace JSP1038.Direct
open Matrix NumberField Realization.Model
open scoped Classical
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]

theorem flow_weight (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜)
    (he : Isometry e) (h : ExpLaw 𝕜) (t : ℝ) :
    scaleArch (singlePlace w e (flow 𝕜 t)) = (Real.exp t : ℂ) ^ w.mult := by
  let g := singlePlace w e (flow 𝕜 t)
  have d : ‖(g w).val.det‖ = Real.exp t ^ 2 := by
    rw [show g = singlePlace w e (flow 𝕜 t) from rfl,singlePlace,Function.update_self]
    change ‖(e.symm.toRingHom.mapMatrix (flow 𝕜 t).val).det‖ = _
    rw [← RingHom.map_det,← he.norm_map_of_map_zero (map_zero e)]
    change ‖e (e.symm _)‖ = _
    rw [e.apply_symm_apply,flow_det h,norm_pow,RCLike.norm_ofReal,
      abs_of_pos (Real.exp_pos t)]
  change (Real.sqrt (∏ v, ‖(g v).val.det‖ ^ v.mult) : ℂ) = _
  rw [Finset.prod_eq_single w]
  · rw [d,← pow_mul,mul_comm 2,pow_mul,Real.sqrt_sq (pow_nonneg (Real.exp_pos t).le _),
      Complex.ofReal_pow]
  · intro v _ hv
    simp [g,singlePlace,hv]
  · simp

end JSP1038.Direct
#print axioms JSP1038.Direct.flow_weight
