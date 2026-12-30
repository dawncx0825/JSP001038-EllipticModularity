import ArchChart

/-! The single infinite place embedding in gln agrees with right
multiplication in the corresponding completion coordinate. -/
noncomputable section
namespace JSP1038.Realization.Model
open Matrix NumberField RamanujanSelberg AutomorphicRepresentation
open scoped Classical
set_option maxHeartbeats 4200000
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
variable (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜) (k : GL (Fin 2) 𝕜)
def singlePlace : Gi K :=
  Function.update 1 w (GeneralLinearGroup.map e.symm.toRingHom k)

theorem single_value : (toSlice (singlePlace w e k)).val = infinitePlaceEmbedding w e k := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Prod.ext
  · funext v
    change ((singlePlace w e k v).val i j) =
      ((1 : Matrix (Fin 2) (Fin 2) (Ad K)) i j).1 v +
        (Pi.single (M := fun u : InfinitePlace K => u.Completion) w (e.symm ((k.val - 1) i j))) v
    have t : ((1 : Matrix (Fin 2) (Fin 2) (Ad K)) i j).1 v =
        (1 : Matrix (Fin 2) (Fin 2) v.Completion) i j := by
      simp only [Matrix.one_apply]
      split <;> rfl
    rw [t]
    by_cases h : v = w
    · subst v
      rw [singlePlace,Function.update_self,Pi.single_eq_same,Matrix.sub_apply,map_sub]
      change e.symm (k.val i j) = _ + (e.symm (k.val i j) - _)
      rw [Matrix.one_apply,Matrix.one_apply]
      split <;> simp
    · rw [singlePlace,Function.update_of_ne h,Pi.single_eq_of_ne h,add_zero]
      rfl
  · change (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRingOf K)) i j =
      ((1 : Matrix (Fin 2) (Fin 2) (Ad K)) i j).2 + 0
    rw [add_zero]
    simp only [Matrix.one_apply]
    split <;> rfl

theorem slice_product (x y : Gi K) :
    (toSlice (x*y)).val = (toSlice x).val * (toSlice y).val := by
  apply ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    funext v
    have h : infAt v (liftArch (x*y)).val = infAt v ((liftArch x).val * (liftArch y).val) := by
      rw [map_mul,inf_lift,inf_lift,inf_lift]
      rfl
    exact congrArg (fun M => M.val i j) h
  · rw [map_mul proj,(toSlice x).property,(toSlice y).property,(toSlice _).property,one_mul]

theorem slice_single (x : Gi K) :
    (toSlice (x * singlePlace w e k)).val = (toSlice x).val * infinitePlaceEmbedding w e k := by
  rw [slice_product,single_value]

theorem single_weight (h : ‖e.symm k.val.det‖ = 1) :
    scaleArch (singlePlace w e k) = 1 := by
  have t : ∀ v, ‖(singlePlace w e k v).val.det‖ = 1 := by
    intro v
    by_cases hv : v = w
    · subst v
      rw [singlePlace,Function.update_self]
      change ‖(e.symm.toRingHom.mapMatrix k.val).det‖ = 1
      rw [← RingHom.map_det]
      exact h
    · simp [singlePlace,hv]
  change (Real.sqrt (∏ v, ‖(singlePlace w e k v).val.det‖ ^ v.mult) : ℂ) = 1
  simp [t]

theorem compact_weight (he : Isometry e) (hk : k.val ∈ unitaryGroup (Fin 2) 𝕜) :
    scaleArch (singlePlace w e k) = 1 := by
  apply single_weight
  rw [← he.norm_map_of_map_zero (map_zero e), e.apply_symm_apply]
  have t := congrArg norm (show k.val.det * star k.val.det = 1 from (det_of_mem_unitary hk).2)
  rw [norm_mul,norm_star,norm_one] at t
  nlinarith [norm_nonneg k.val.det]

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.compact_weight
#print axioms JSP1038.Realization.Model.slice_single
#print axioms JSP1038.Realization.Model.single_weight
