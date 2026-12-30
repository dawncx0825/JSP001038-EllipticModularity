import FiniteRealization
import Split

/-! The cuspidal realization on the entire restricted tensor product. -/
noncomputable section
namespace JSP1038.Realization.Model
open MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation LocalCorrespondence
open PiTensorProduct Filter FiniteTensor
open scoped TensorProduct Classical
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K]
variable {r : Rec} {π : Rep K 2} {ψ : Fam K 2} (M : Model r π ψ)

abbrev fiber (p : MainClauses.ArithmeticGeometry.FlathDecomposition.Place K) := (M.c.V p : Type)
abbrev arch := Split.B M.fiber
abbrev fin := Flath.restricted M.factors.ref

def realize : M.arch ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] AdelicFunction K 2 :=
  M.T.comp (Split.join M.fiber M.e)

theorem injective : Function.Injective M.realize := by
  intro x y h
  apply sub_eq_zero.mp
  apply (Split.injective M.fiber M.e)
  erw [map_zero]
  apply M.faithful _ (Split.mem M.fiber M.e _)
  change M.realize (x - y) = 0
  erw [map_sub,h,sub_self]

theorem range : LinearMap.range M.realize = π.V := by
  erw [← M.onto]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,Split.mem M.fiber M.e x,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨x,rfl⟩ := Split.onto M.fiber M.e t ht
    exact ⟨x,rfl⟩

def translate (g : Gf K) : Module.End ℂ (AdelicFunction K 2) where
  toFun := rt (finiteAdelicInclusion g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem equivariant (g : Gf K) :
    M.realize.comp (TensorProduct.map LinearMap.id (M.factors.action g)) =
      (translate g).comp M.realize := by
  apply Split.ext M.fiber M.e
  intro y x hx v
  change M.T (Split.join M.fiber M.e
      (TensorProduct.map (LinearMap.id : M.arch →ₗ[ℂ] M.arch) (M.factors.action g)
        (tprod ℂ y ⊗ₜ[ℂ] v))) =
    translate g (M.T (Split.join M.fiber M.e (tprod ℂ y ⊗ₜ[ℂ] v)))
  erw [TensorProduct.map_tmul,Split.join_apply,Split.join_apply]
  change M.T (Split.combine M.fiber (tprod ℂ y ⊗ₜ[ℂ] M.factors.full g (tprod ℂ x))) =
    translate g (M.T (Split.combine M.fiber (tprod ℂ y ⊗ₜ[ℂ] tprod ℂ x)))
  erw [M.factors.pure_action,Split.combine_pure,Split.combine_pure]
  exact M.finite g _ _ (Split.tail M.fiber M.e x y hx) (fun _ => rfl) (fun _ => rfl)

theorem map_scalar {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (p q : Module.End ℂ B)
    (c : ℂ) (h : ∀ x, p x = c • q x) (u : A ⊗[ℂ] B) :
    TensorProduct.map LinearMap.id p u = c • TensorProduct.map LinearMap.id q u := by
  induction u using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add,map_add,smul_add,a,b]
  | tmul y x => rw [TensorProduct.map_tmul,TensorProduct.map_tmul,h,TensorProduct.tmul_smul]

theorem twisted (g : Gf K) (u : M.arch ⊗[ℂ] (M.fin : Type)) :
    M.realize (TensorProduct.map LinearMap.id (M.factors.twisted.action g) u) =
      (∏ᶠ v, half v (atPlace v g)) • rt (finiteAdelicInclusion g) (M.realize u) := by
  let c := ∏ᶠ v, half v (atPlace v g)
  have act := map_scalar (B := (M.fin : Type)) (M.factors.twisted.action g)
    (M.factors.action g) c (M.factors.twist_action g) u
  exact (congrArg M.realize act).trans ((map_smul M.realize c _).trans
    (congrArg (c • ·) (LinearMap.congr_fun (M.equivariant g) u)))

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.injective
#print axioms JSP1038.Realization.Model.range
#print axioms JSP1038.Realization.Model.equivariant
#print axioms JSP1038.Realization.Model.twisted
