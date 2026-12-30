import JSP1038.Compact
import JSP1038.Cuspidal
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The lowest-degree tensor product and its finite-adelic multiplicity.
The compact realizations are inputs, not assumed dimensions. -/
noncomputable section
namespace JSP1038
open NumberField NumberField.InfinitePlace Module Compact MeasureTheory
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure RealType where
  G : Type
  [grp : Group G]
  tangent : Representation ℂ G (Bool → ℂ)
  quarter : ∃ j, ∀ v, tangent j v = -v

structure ComplexType where
  G : Type
  [grp : Group G]
  T : Type
  δ : T → G
  χ : T → ℂ
  tangent : Representation ℂ G (Option Bool → ℂ)
  weights : ∀ t v i, tangent (δ t) v i = adjointWeight χ t i * v i
  regular : ∃ t, χ t ≠ 0 ∧ χ t * χ t ≠ 1

attribute [instance] RealType.grp ComplexType.grp

theorem RealType.noConstant (r : RealType) [MeasurableSpace r.G] [MeasurableMul r.G]
    (μ : Measure r.G) [Measure.IsMulRightInvariant μ] (f : maps r.tangent) :
    meanZero μ f := real_one μ r.quarter f

abbrev Rv (K : Type) [Field K] [NumberField K] := {w : InfinitePlace K // IsReal w}
abbrev Cv (K : Type) [Field K] [NumberField K] := {w : InfinitePlace K // IsComplex w}

structure Arch (K : Type) [Field K] [NumberField K] where
  R : Rv K → RealType
  C : Cv K → ComplexType

namespace Arch
variable (A : Arch K)

abbrev RW (v : Rv K) := maps (A.R v).tangent
abbrev CW (v : Cv K) := induced (A.C v).δ (A.C v).χ (A.C v).tangent

def realBasis (v : Rv K) : Basis Bool ℂ (A.RW v) :=
  (Pi.basisFun ℂ Bool).map (twoLines (A.R v).tangent).symm

def complexBasis (v : Cv K) : Basis Unit ℂ (A.CW v) :=
  let s := A.C v
  (Basis.singleton Unit ℂ).map (oneLine s.δ s.χ s.tangent s.weights s.regular).symm

abbrev W := (⨂[ℂ] v : Rv K, (A.RW v : Type)) ⊗[ℂ]
            (⨂[ℂ] v : Cv K, (A.CW v : Type))

def basis : Basis (Fin (2 ^ nrRealPlaces K)) ℂ A.W := by
  classical
  let b := (Basis.piTensorProduct A.realBasis).tensorProduct (Basis.piTensorProduct A.complexBasis)
  exact b.reindex (Fintype.equivOfCardEq (by
    simp [nrRealPlaces]))

theorem dimension : finrank ℂ A.W = 2 ^ nrRealPlaces K := by
  rw [finrank_eq_card_basis A.basis,Fintype.card_fin]

theorem lowest (central : ℕ) (localDegree : InfinitePlace K → ℕ)
    (h : ∀ v, 0 < localDegree v) :
    bottomDegree K ≤ central + ∑ v, localDegree v ∧
    (bottomDegree K = central + ∑ v, localDegree v ↔
      central = 0 ∧ ∀ v, localDegree v = 1) := by
  have e : bottomDegree K = ∑ _v : InfinitePlace K, 1 := by
    simp [bottomDegree,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have he : (∑ _v : InfinitePlace K, 1) ≤ ∑ v, localDegree v :=
    Finset.sum_le_sum fun v _ => h v
  rw [e]
  refine ⟨by omega,?_⟩
  constructor
  · intro hh
    refine ⟨by omega,fun v => ?_⟩
    by_contra hne
    have ht : (∑ _v : InfinitePlace K, 1) < ∑ v, localDegree v := Finset.sum_lt_sum
      (fun i _ => show 1 ≤ localDegree i from h i) ⟨v,Finset.mem_univ v,by have := h v; omega⟩
    omega
  · rintro ⟨rfl,hl⟩
    simp [hl]

abbrev action (π : Representation ℂ (Gf K) V) : Representation ℂ (Gf K) (A.W ⊗[ℂ] V) :=
  (Representation.trivial ℂ (Gf K) A.W).tprod π

def split : (A.W ⊗[ℂ] V) ≃ₗ[ℂ] (⨁ _i : Fin (2 ^ nrRealPlaces K), V) :=
  (TensorProduct.equivFinsuppOfBasisLeft A.basis).trans
    ((Finsupp.linearEquivFunOnFinite ℂ V _).trans
      (DirectSum.linearEquivFunOnFintype ℂ _ (fun _ => V)).symm)

theorem split_apply (x : A.W) (v : V) (i : Fin (2 ^ nrRealPlaces K)) :
    A.split (x ⊗ₜ[ℂ] v) i = A.basis.repr x i • v := by
  change (TensorProduct.equivFinsuppOfBasisLeft A.basis (x ⊗ₜ[ℂ] v)) i = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]

theorem translate (π : Representation ℂ (Gf K) V) (g : Gf K) (x : A.W ⊗[ℂ] V) :
    A.split (A.action π g x) = Copies π g (A.split x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x v =>
    unfold action
    rw [Representation.tprod_apply,TensorProduct.map_tmul]
    change A.split (x ⊗ₜ[ℂ] π g v) = _
    ext i
    rw [split_apply,Copies,Representation.directSum_apply,DirectSum.lmap_apply,
      split_apply,map_smul]

local instance : AddCommGroup (A.W ⊗[ℂ] V) := Module.addCommMonoidToAddCommGroup ℂ

theorem bottom_of_cusp (π : Representation ℂ (Gf K) V)
    (C : CuspTower (K := K) (V := A.W ⊗[ℂ] V) (A.action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) := by
  obtain ⟨f,hf,he⟩ := embeds_of_classes C.classes
  have h : Embeds (Copies π) (targetAction K (bottomDegree K)) := by
    refine ⟨f.comp A.split.symm.toLinearMap,hf.comp A.split.symm.injective,fun g x => ?_⟩
    obtain ⟨x,rfl⟩ := A.split.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,← A.translate,
      LinearEquiv.symm_apply_apply,he]
  exact ⟨h,single_of_copies h⟩
end Arch
end JSP1038
