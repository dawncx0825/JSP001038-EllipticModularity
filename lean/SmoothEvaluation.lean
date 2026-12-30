import MixedChart
import SmoothWeight

/-! Smooth normalized coefficients for every actual tensor in the
automorphic realization. No hypothesis on differential forms is needed. -/
noncomputable section
namespace JSP1038.Realization.Model
open NumberField Matrix AutomorphicRepresentation
open scoped ContDiff Classical TensorProduct
set_option maxHeartbeats 6600000
variable {K : Type} [Field K] [NumberField K]

theorem mixed_regular (x : Gi K) : (mixedGL x).val ∈ Regular K :=
  (Matrix.isUnit_iff_isUnit_det _).mp (mixedGL x).isUnit

theorem weight_mixed (x : Gi K) : mixedWeight (mixedGL x).val = scaleArch x := by
  change (Real.sqrt (∏ v : InfinitePlace K, absolute v (mixedGL x).val ^ v.mult) : ℂ) =
    (Real.sqrt (∏ v : InfinitePlace K, ‖(x v).val.det‖ ^ v.mult) : ℂ)
  congr 2
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (· ^ v.mult)
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let m := (archProj (toSlice x).val).val
  let p : InfiniteAdeleRing K →+* v.Completion :=
    Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v
  change ‖p (e.symm (e.toRingHom.mapMatrix m).det)‖ = ‖(x v).val.det‖
  rw [← RingHom.map_det]
  have he : e.symm (e.toRingHom m.det) = m.det := e.symm_apply_apply _
  rw [he,RingHom.map_det]
  rfl

def SmoothScalar (f : Gi K → ℂ) : Prop :=
  ∃ Φ : Mixed K → ℂ, ContDiffOn ℝ ∞ Φ (Regular K) ∧
    ∀ x, f x = Φ (mixedGL x).val

theorem smooth_aut {f : GA K → ℂ} (a : IsAut f) :
    SmoothScalar (normalize (fun z : Slice K => f z.val)) := by
  obtain ⟨Φ,hΦ,h⟩ := a.smooth 1
  refine ⟨fun y => mixedWeight y * Φ y, smooth_weight.mul hΦ,fun x => ?_⟩
  change scaleArch x * f (toSlice x).val = _
  have b := h (mixedGL x)
  rw [one_mul,j_mixed] at b
  exact congrArg₂ (· * ·) (weight_mixed x).symm b

variable {r : LocalCorrespondence.Rec} {π : Rep K 2} {ψ : Fam K 2}
variable (M : Model r π ψ)

theorem smooth_tensor (u : M.arch ⊗[ℂ] (M.fin : Type)) :
    SmoothScalar (normalize (fun z : Slice K => M.realize u z.val)) :=
  smooth_aut (π.aut _ (by rw [← M.range]; exact ⟨u,rfl⟩))

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.mixed_regular
#print axioms JSP1038.Realization.Model.weight_mixed
#print axioms JSP1038.Realization.Model.smooth_tensor
