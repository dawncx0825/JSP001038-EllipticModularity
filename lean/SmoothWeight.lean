import ArchChart

/-! Smooth determinant factor on the mixed-space coordinates used by gln. -/
noncomputable section
namespace JSP1038.Realization.Model
open NumberField Matrix AutomorphicRepresentation InfinitePlace.Completion
open scoped ContDiff Classical
set_option maxHeartbeats 5600000
variable {K : Type} [Field K] [NumberField K]

abbrev Mixed (K : Type) [Field K] [NumberField K] := Fin 2 → Fin 2 → InfiniteAdeleSpace K
abbrev Regular (K : Type) [Field K] [NumberField K] : Set (Mixed K) :=
  {x | IsUnit (Matrix.of x).det}

def absolute (v : InfinitePlace K) (x : Mixed K) : ℝ :=
  ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (Matrix.of x).det v‖

theorem absolute_ne (v : InfinitePlace K) (x : Mixed K) (hx : x ∈ Regular K) :
    absolute v x ≠ 0 := by
  let e : InfiniteAdeleSpace K →+* v.Completion :=
    (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom
  exact norm_ne_zero_iff.mpr ((show IsUnit (Matrix.of x).det from hx).map e).ne_zero

theorem absolute_smooth (v : InfinitePlace K) :
    ContDiffOn ℝ ∞ (absolute v) (Regular K) := by
  rcases v.isReal_or_isComplex with h|h
  · let a : {w : InfinitePlace K // w.IsReal} := ⟨v,h⟩
    have e : absolute v = fun x : Mixed K => ‖(Matrix.of x).det.1 a‖ := by
      funext x
      let y := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (Matrix.of x).det
      have t : extensionEmbeddingOfIsReal h (y v) = (Matrix.of x).det.1 a :=
        congrArg (fun z => z.1 a) ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _)
      rw [← t, (isometry_extensionEmbeddingOfIsReal h).norm_map_of_map_zero (map_zero _)]
      rfl
    rw [e]
    apply ContDiffOn.norm ℝ
    · simp only [Matrix.det_fin_two,Matrix.of_apply,Prod.fst_sub,Prod.fst_mul,Pi.sub_apply,Pi.mul_apply]
      fun_prop
    · intro x hx
      exact norm_ne_zero_iff.mp ((congrFun e x) ▸ absolute_ne v x hx)
  · let a : {w : InfinitePlace K // w.IsComplex} := ⟨v,h⟩
    have e : absolute v = fun x : Mixed K => ‖(Matrix.of x).det.2 a‖ := by
      funext x
      let y := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (Matrix.of x).det
      have t : extensionEmbedding v (y v) = (Matrix.of x).det.2 a :=
        congrArg (fun z => z.2 a) ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _)
      rw [← t, (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)]
      rfl
    rw [e]
    apply ContDiffOn.norm ℝ
    · simp only [Matrix.det_fin_two,Matrix.of_apply,Prod.snd_sub,Prod.snd_mul,Pi.sub_apply,Pi.mul_apply]
      fun_prop
    · intro x hx
      exact norm_ne_zero_iff.mp ((congrFun e x) ▸ absolute_ne v x hx)

def mixedWeight (x : Mixed K) : ℂ := Real.sqrt (∏ v : InfinitePlace K, absolute v x ^ v.mult)

theorem smooth_weight : ContDiffOn ℝ ∞ (mixedWeight (K := K)) (Regular K) := by
  apply Complex.ofRealCLM.contDiff.comp_contDiffOn
  apply ContDiffOn.sqrt
  · exact contDiffOn_prod fun v _ => (absolute_smooth v).pow _
  · exact fun x hx => Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (absolute_ne v x hx)

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.smooth_weight
