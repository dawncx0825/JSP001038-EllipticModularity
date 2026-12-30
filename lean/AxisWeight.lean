import AxisPaths

noncomputable section
namespace JSP1038.Direct
open Realization.Model Matrix
variable {K : Type} [Field K] [NumberField K]

theorem coordR_weight (w : Rv K) (k : Bool) (t : ℝ) :
    scaleArch (coordR w k t) = 1 := by
  have h : (RealVector.path (RealVector.axis k) t).val.det = 1 := by
    cases k
    · change (NormedSpace.exp (t • (!![1,0;0,-1] : RealVector.R))).det = 1
      rw [RealVector.exp_diag,RealVector.det_diag]
    · exact (congrArg Matrix.det (exp_cross real_law (one_mul (1 : ℝ)) t)).trans
        (hyper_det (one_mul 1) t)
  apply single_weight
  rw [h,map_one,norm_one]

theorem coordC_weight (w : Cv K) (k : Fin 3) (t : ℝ) :
    scaleArch (coordC w k t) = 1 := by
  apply single_weight
  rw [ComplexVector.path_det, map_one, norm_one]

end JSP1038.Direct
#print axioms JSP1038.Direct.coordR_weight
#print axioms JSP1038.Direct.coordC_weight
