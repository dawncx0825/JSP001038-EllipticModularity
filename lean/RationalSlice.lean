import CompactRestriction

/-! Rational translations on the slice with identity finite coordinate.
Keep the finite half determinant visible without a product formula assumption. -/
noncomputable section
namespace JSP1038.Realization.Model
open NumberField AutomorphicRepresentation Matrix Adelic FiniteTensor
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K]

def adelicDiag : RationalGroup K →* GA K :=
  GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K))

def finiteDiag : RationalGroup K →* Gf K :=
  GeneralLinearGroup.map (algebraMap K _)

theorem proj_diag (γ : RationalGroup K) : proj (adelicDiag γ) = finiteDiag γ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

def archProj : GA K →* GL (Fin 2) (InfiniteAdeleRing K) :=
  GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRingOf K))

theorem fst_incl (g : Gf K) : archProj (finiteAdelicInclusion g) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ((1 : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad K)) i j).1 + 0 =
    (1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) i j
  rw [add_zero]
  simp only [Matrix.one_apply]
  split <;> rfl

theorem ext {x y : GA K} (h : archProj x = archProj y) (k : proj x = proj y) : x = y := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Prod.ext (congrArg (fun a => a.val i j) h) (congrArg (fun a => a.val i j) k)

def incl : Gf K →* GA K where
  toFun := finiteAdelicInclusion
  map_one' := ext (by rw [fst_incl,map_one]) (by rw [section_proj,map_one])
  map_mul' g h := ext (by rw [map_mul archProj,fst_incl,fst_incl,fst_incl,one_mul])
    (by rw [map_mul proj,section_proj,section_proj,section_proj])

def scaleFinite : Gf K →* ℂ where
  toFun g := ∏ᶠ v, half v (atPlace v g)
  map_one' := by simp
  map_mul' g h := by
    have finite (a : Gf K) : (Function.mulSupport (fun v => half v (atPlace v a))).Finite :=
      (almost a).mono fun v hv => half_integral v _ hv
    simp only [map_mul]
    exact finprod_mul_distrib (finite g) (finite h)

abbrev Slice (K : Type) [Field K] [NumberField K] := {z : GA K // proj z = 1}

def move (γ : RationalGroup K) (z : Slice K) : Slice K :=
  ⟨adelicDiag γ⁻¹ * z.val * incl (finiteDiag γ),by
    change proj (adelicDiag γ⁻¹ * z.val * finiteAdelicInclusion (finiteDiag γ)) = _
    rw [map_mul,map_mul,proj_diag,z.property,section_proj,mul_one,map_inv,inv_mul_cancel]⟩

theorem move_one (z : Slice K) : move 1 z = z := by
  apply Subtype.ext
  simp [move]

theorem move_mul (a b : RationalGroup K) (z : Slice K) :
    move (a*b) z = move b (move a z) := by
  apply Subtype.ext
  simp only [move,_root_.mul_inv_rev,map_mul,mul_assoc]

def sliceAction : Representation ℂ (RationalGroup K) (Slice K → ℂ) where
  toFun γ :=
    { toFun := fun f z => scaleFinite (finiteDiag γ) * f (move γ z)
      map_add' := by intros; funext z; simp [mul_add]
      map_smul' := by intros; funext z; simp [mul_left_comm] }
  map_one' := by ext f z; simp [move_one]
  map_mul' a b := by ext f z; simp [move_mul,mul_assoc]

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.sliceAction
