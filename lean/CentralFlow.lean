import SinglePlace

/-! The central one-parameter subgroup in the normalization of gln's lie. -/
noncomputable section
namespace JSP1038.Direct
open Matrix RamanujanSelberg
set_option maxHeartbeats 5000000

def flow (𝕜 : Type) [RCLike 𝕜] (t : ℝ) : GL (Fin 2) 𝕜 :=
  (Matrix.isUnit_exp ((t : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))).unit

def ExpLaw (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ t : ℝ, NormedSpace.exp (t : 𝕜) = (Real.exp t : 𝕜)

theorem real_law : ExpLaw ℝ := by
  intro t
  exact (congrFun Real.exp_eq_exp_ℝ t).symm

theorem complex_law : ExpLaw ℂ := by
  intro t
  exact (congrFun Complex.exp_eq_exp_ℂ (t : ℂ)).symm.trans (Complex.ofReal_exp t).symm

variable {𝕜 : Type} [RCLike 𝕜] (h : ExpLaw 𝕜)
include h
theorem flow_val (t : ℝ) : (flow 𝕜 t).val =
    Matrix.diagonal (fun _ => (Real.exp t : 𝕜)) := by
  change NormedSpace.exp ((t : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) = _
  rw [smul_one_eq_diagonal,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp]
  exact h t

theorem flow_zero : flow 𝕜 0 = 1 := by
  apply Units.ext
  rw [flow_val h, Real.exp_zero, RCLike.ofReal_one, diagonal_one]
  rfl

theorem flow_add (s t : ℝ) : flow 𝕜 (s+t) = flow 𝕜 s * flow 𝕜 t := by
  apply Units.ext
  rw [Units.val_mul,flow_val h,flow_val h,flow_val h,diagonal_mul_diagonal,Real.exp_add,
    RCLike.ofReal_mul]

theorem flow_comm (t : ℝ) (g : GL (Fin 2) 𝕜) : g * flow 𝕜 t = flow 𝕜 t * g := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,flow_val h]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]

theorem flow_tri (t : ℝ) : (flow 𝕜 t).val.BlockTriangular id := by
  rw [flow_val h]
  intro i j hij
  exact diagonal_apply_ne _ (ne_of_gt hij)

theorem flow_det (t : ℝ) : (flow 𝕜 t).val.det = (Real.exp t : 𝕜)^2 := by
  rw [flow_val h,det_diagonal,Fin.prod_univ_two,sq]

end JSP1038.Direct
#print axioms JSP1038.Direct.flow_add
#print axioms JSP1038.Direct.flow_comm
#print axioms JSP1038.Direct.flow_det
