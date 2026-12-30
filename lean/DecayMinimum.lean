import DecayVolume
import DecayRow
import ArchChart
import SiegelArch

noncomputable section
namespace JSP1038.Decay
open AutomorphicRepComparison AutomorphicRepresentationsGL NumberField
open RankinSelbergTheory (IsSmoothBoundedCuspidal)
open scoped Classical
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K]

open RankinSelbergTheory Realization.Model
open RamanujanSelberg.AdelicModelIsomorphism
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂)

open Adelic InfinitePlace.Completion

omit [NumberField K] in
theorem eval_norm (x : Gi K) (v : InfinitePlace K) (i j : Fin 2) :
    ‖evalArch v x i j‖ = ‖(x v).val i j‖ :=
  (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _

theorem row_bound {x : Gi K} {C : ℝ} (p : 0 < C) (h : Siegel.shape C x) :
    mv (model x) ≤ C := by
  have e : (model x).2 = 1 := Units.ext rfl
  apply (row_min _ e).trans
  refine (pi_norm_le_iff_of_nonneg p.le).mpr fun j => ?_
  rw [Prod.norm_def,max_le_iff]
  have q (v : InfinitePlace K) : ‖(x v).val 0 j‖ ≤ C := by
    rw [← eval_norm]
    exact (h v).1 j
  have a := isAdelicModelComparison_productModelEquiv (toSlice x).val
  constructor
  · apply (pi_norm_le_iff_of_nonneg p.le).mpr
    intro v
    change ‖((model x).1.1 v).val 0 j‖ ≤ C
    rw [model,equiv,(a.1 v)]
    exact ((isometry_extensionEmbeddingOfIsReal v.property).norm_map_of_map_zero
      (map_zero _) ((x v.val).val 0 j)).le.trans (q v.val)
  · apply (pi_norm_le_iff_of_nonneg p.le).mpr
    intro v
    change ‖((model x).1.2 v).val 0 j‖ ≤ C
    rw [model,equiv,(a.2.1 v)]
    exact ((isometry_extensionEmbedding v.val).norm_map_of_map_zero
      (map_zero _) ((x v.val).val 0 j)).le.trans (q v.val)

end JSP1038.Decay
#print axioms JSP1038.Decay.row_bound
