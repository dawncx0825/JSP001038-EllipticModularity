import DecayTransfer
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

open Adelic
def volume (x : Gi K) := ∏ v : InfinitePlace K, ‖(evalArch v x).det‖ ^ v.mult

def model (x : Gi K) : RamanujanSelberg.GK K 2 := equiv K (toSlice x).val

theorem volume_pos (x : Gi K) : 0 < volume x :=
  Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.mpr (eval_det v x)) _

omit [NumberField K] in
theorem arch_eq (x : Gi K) (v : InfinitePlace K) :
    ‖(evalArch v x).det‖ = ‖(x v).val.det‖ := by
  have h := (InfinitePlace.Completion.extensionEmbedding v).map_det (x v).val
  change _ = (evalArch v x).det at h
  rw [← h]
  exact (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _

theorem volume_eq (x : Gi K) :
    ad (model x) = volume x := by
  have h := Ea.abs_iff (e := equiv K) isAdelicModelComparison_productModelEquiv (toSlice x).val
  have f : (toSlice x).val.val.det.2 = 1 := by
    exact (sn.map_det (matrixAt x)).trans (Matrix.det_one (n := Fin 2) (R := AF K))
  have a (v : InfinitePlace K) : (toSlice x).val.val.det.1 v = (x v).val.det :=
    (infMap v).map_det (matrixAt x)
  rw [ad,model,← h,AutomorphicRepresentation.adelicAbs,f]
  simp only [a,volume,arch_eq]
  have r (v : RamanujanSelberg.Pl K) : ‖(1 : AF K) v‖ = 1 := norm_one
  simp only [r,finprod_one,mul_one]

theorem scale_eq (x : Gi K) : scaleArch x = (Real.sqrt (volume x) : ℂ) := by
  simp only [volume,arch_eq]; rfl

theorem time_eq (x : Gi K) :
    tG (model x) = Real.log (volume x) / (2 * (dK K : ℝ)) := by
  rw [← volume_eq,tG,ad,Fintype.card_fin,Nat.cast_ofNat]

end JSP1038.Decay
#print axioms JSP1038.Decay.volume_eq
#print axioms JSP1038.Decay.scale_eq
#print axioms JSP1038.Decay.time_eq
