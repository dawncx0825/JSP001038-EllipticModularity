import SiegelReduction
import SiegelArch

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open RamanujanBound.Cusp GaussianFoundations.Ideles

abbrev block (K : Type) [Field K] [NumberField K] (t : Fin 2 → ℝ) : G K :=
  divide (torus K t)

theorem block_finite (t : Fin 2 → ℝ) : (block K t).1 = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  change finiteProj ((torus K t).val i j) = (1 : Matrix (Fin 2) (Fin 2) (AF K)) i j
  rw [coe_torus,Matrix.diagonal_apply,Matrix.one_apply]
  split
  · rfl
  · rfl

theorem block_eval (t : Fin 2 → ℝ) (v : InfinitePlace K) :
    evalArch v (block K t).2 = Matrix.diagonal (fun i => (Real.exp (t i) : ℂ)) := by
  ext i j
  change InfinitePlace.Completion.extensionEmbedding v
    (infiniteProj v ((torus K t).val i j)) = _
  rw [coe_torus,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · exact extensionEmbedding_of_arch (arch_dilate _) _
  · rw [map_zero,map_zero]

theorem common_eval (t : ℝ) (v : InfinitePlace K) :
    evalArch v (block K (fun _ => t)).2 = (Real.exp t : ℂ) • (1 : Mat) := by
  rw [block_eval]
  ext i j
  simp only [Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split <;> simp

theorem common_right (t : ℝ) : atInfinity (block K (fun _ => t)).2 := by
  refine ⟨Real.exp t,Real.exp_pos _,fun v => ?_⟩
  let A := evalArch v (block K (fun _ => t)).2
  change Aᴴ * A = _ ∧ (v.IsReal → A.det = _)
  rw [show A = _ from common_eval t v]
  simp [-Complex.ofReal_exp,smul_smul,sq]
  rw [← Complex.ofReal_mul]
  rfl

def flip : RationalGroup K :=
  GeneralLinearGroup.mkOfDetNeZero !![0,1;1,0] (by simp [det_fin_two])

theorem eval_flip (v : InfinitePlace K) : evalArch v (JSP1038.diagonal flip).2 =
    !![0,1;1,0] := by
  ext i j
  rw [eval_entry]
  fin_cases i <;> fin_cases j <;> simp [flip]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.block_finite
#print axioms JSP1038.Siegel.block_eval
#print axioms JSP1038.Siegel.common_right
#print axioms JSP1038.Siegel.eval_flip
