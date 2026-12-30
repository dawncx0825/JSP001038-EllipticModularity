import FiberMean

noncomputable section
namespace JSP1038.Fiber
open Adelic Siegel Matrix NumberField MeasureTheory Filter Topology
open RamanujanBound.Cusp RamanujanBound.Statement
open scoped Classical MatrixGroups
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K]
variable (D : Domain 2 K) (x : G K)

open InfinitePlace.Completion Tangent

theorem special_arch (y : Gi K) (h : ∀ v, (evalArch v y).det = 1) :
    Special (1,y) := by
  have p : (joinMat (1,y)).det = 1 := by
    apply Prod.ext
    · funext v
      change infiniteProj v (joinMat (1,y)).det = 1
      rw [RingHom.map_det]
      change (y v).val.det = 1
      apply (isometry_extensionEmbedding v).injective
      rw [map_one,RingHom.map_det]
      exact h v
    · change finiteProj (joinMat (1,y)).det = 1
      rw [RingHom.map_det]
      exact det_one
  exact ⟨⟨_,p⟩,Prod.ext (GeneralLinearGroup.ext fun _ _ => rfl)
      (funext fun _ => GeneralLinearGroup.ext fun _ _ => rfl)⟩

theorem complex_flow {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    (t u : ℝ) :
    NormedSpace.exp (((t+u : ℝ) : ℂ) • A) =
      NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp ((u : ℂ) • A) := by
  rw [Complex.ofReal_add,add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)

end JSP1038.Fiber
#print axioms JSP1038.Fiber.special_arch
#print axioms JSP1038.Fiber.complex_flow
