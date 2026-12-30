import DeterminantWeight

/-! Identify the finite-unit slice with the product of archimedean
matrix groups, then remove the rational character. -/
noncomputable section
namespace JSP1038.Realization.Model
open NumberField Matrix Adelic FiniteTensor
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K]

def infMap (v : InfinitePlace K) : RamanujanSelberg.Ad K →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
    (RingHom.fst _ _)

def infAt (v : InfinitePlace K) : GA K →* GL (Fin 2) v.Completion :=
  GeneralLinearGroup.map (infMap v)

def matrixAt (x : Gi K) : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad K) :=
  fun i j => (fun v => (x v).val i j,(1 : Matrix (Fin 2) (Fin 2) (AF K)) i j)

theorem matrix_pair (x : Gi K) : matrixAt x * matrixAt x⁻¹ = 1 := by
  apply Matrix.ext
  intro i j
  apply Prod.ext
  · funext v
    change ((infMap v).mapMatrix (matrixAt x * matrixAt x⁻¹)) i j =
      ((infMap v).mapMatrix 1) i j
    rw [map_mul,map_one]
    exact congrArg (fun M => M i j) (Units.mul_inv (x v))
  · let r : RamanujanSelberg.Ad K →+* AF K := RingHom.snd (InfiniteAdeleRing K) (AF K)
    change (r.mapMatrix (matrixAt x * matrixAt x⁻¹)) i j = (r.mapMatrix 1) i j
    rw [map_mul,map_one]
    exact congrArg (fun M => M i j) (one_mul (1 : Matrix (Fin 2) (Fin 2) (AF K)))

def liftArch (x : Gi K) : Slice K :=
  ⟨⟨matrixAt x,matrixAt x⁻¹,matrix_pair x,by simpa using matrix_pair x⁻¹⟩,
    Units.ext rfl⟩

theorem inf_lift (v : InfinitePlace K) (x : Gi K) :
    infAt v (liftArch x).val = x v := Units.ext rfl

theorem slice_ext (x y : Slice K) (h : ∀ v, infAt v x.val = infAt v y.val) : x = y := by
  apply Subtype.ext
  apply ext _ (x.property.trans y.property.symm)
  apply Units.ext
  apply Matrix.ext
  intro i j
  funext v
  exact congrArg (fun M => M.val i j) (h v)

def toSlice : Gi K ≃ Slice K where
  toFun := liftArch
  invFun z v := infAt v z.val
  left_inv x := funext fun v => inf_lift v x
  right_inv _z := slice_ext _ _ (fun v => inf_lift v _)

theorem move_lift (γ : RationalGroup K) (x : Gi K) :
    move γ (toSlice x) = toSlice ((JSP1038.diagonal γ⁻¹).2 * x) := by
  apply slice_ext
  intro v
  have h : infAt v (incl (finiteDiag γ)) = 1 := by
    let e : GL (Fin 2) (InfiniteAdeleRing K) →* GL (Fin 2) v.Completion :=
      GeneralLinearGroup.map (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v)
    exact (congrArg e (fst_incl (finiteDiag γ))).trans (map_one e)
  change infAt v (adelicDiag γ⁻¹ * (liftArch x).val * incl (finiteDiag γ)) =
    infAt v (liftArch _).val
  rw [map_mul,map_mul,h,mul_one,inf_lift,inf_lift]
  rfl

def normalize : (Slice K → ℂ) →ₗ[ℂ] Gi K → ℂ where
  toFun f x := scaleArch x * f (toSlice x)
  map_add' := by intros; funext x; simp [mul_add]
  map_smul' := by intros; funext x; simp [mul_left_comm]

theorem normalize_inj : Function.Injective (normalize (K := K)) := by
  intro f g e
  funext z
  obtain ⟨x,rfl⟩ := toSlice.surjective z
  have ne : scaleArch x ≠ 0 := by
    intro h
    have t := map_mul scaleArch x x⁻¹
    rw [mul_inv_cancel,map_one,h,zero_mul] at t
    exact one_ne_zero t
  exact mul_left_cancel₀ ne (congrFun e x)

theorem normalize_action (γ : RationalGroup K) (f : Slice K → ℂ) (x : Gi K) :
    normalize (sliceAction γ f) x = normalize f ((JSP1038.diagonal γ⁻¹).2 * x) := by
  change scaleArch x * (scaleFinite (finiteDiag γ) * f (move γ (toSlice x))) =
    scaleArch _ * f (toSlice _)
  rw [weight_eq,move_lift,mul_assoc]

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.toSlice
#print axioms JSP1038.Realization.Model.normalize_inj
#print axioms JSP1038.Realization.Model.normalize_action
