import InsertFinite
import LocalSchur

noncomputable section
namespace JSP1038.FiniteTensor
open Flath Multi Function Filter PiTensorProduct Topology NumberField IsDedekindDomain Congruence
open scoped Classical TensorProduct
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] [NumberField K]

namespace Factors
variable {Y : Place K → Type} [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)]
variable (F : Factors Y) (S : Subrepresentation F.action)

def lifted := S.toSubmodule.map (restricted F.ref).subtype

theorem stable_algebra (v : Place K) (α : FreeAlgebra ℂ (GroupAt v)) :
    ∀ x ∈ F.lifted S, atOne v (FreeAlgebra.lift ℂ (F.localRep v) α) x ∈ F.lifted S := by
  induction α using FreeAlgebra.induction with
  | grade0 c =>
    intro x hx
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,atOne_one]
    exact Submodule.smul_mem _ _ hx
  | grade1 g =>
    rintro _ ⟨y,hy,rfl⟩
    rw [FreeAlgebra.lift_ι_apply,← F.insert_full]
    exact ⟨_,S.apply_mem_toSubmodule (insertAt v g) hy,rfl⟩
  | mul a b ha hb =>
    intro x hx
    rw [map_mul,← atOne_mul]
    exact ha _ (hb _ hx)
  | add a b ha hb =>
    intro x hx
    rw [map_add,map_add,LinearMap.add_apply]
    exact add_mem (ha x hx) (hb x hx)

theorem stable_all (h : ∀ v, (F.localRep v).IsIrreducible) (v : Place K)
    (φ : Module.End ℂ (Y v)) (x) (hx : x ∈ F.lifted S) :
    atOne v φ x ∈ F.lifted S := by
  let := local_second v
  have a := local_simple _ (h v)
  have b := local_schur _ a (F.smooth v)
  obtain ⟨s,hs⟩ := atOne_finite v x
  obtain ⟨α,hα⟩ := density _ _ _ a b s φ
  rw [← hs _ φ hα]
  exact F.stable_algebra S v α x hx

theorem irreducible (h : ∀ v, (F.localRep v).IsIrreducible)
    (nt : Nontrivial (restricted F.ref : Type)) : F.action.IsIrreducible := by
  let : Nontrivial (Subrepresentation F.action) := ⟨⊥,⊤,fun e =>
    bot_ne_top (α := Submodule ℂ (restricted F.ref : Type))
      (congrArg Subrepresentation.toSubmodule e)⟩
  refine IsSimpleOrder.mk fun S => ?_
  by_cases hs : S = ⊥
  · exact Or.inl hs
  right
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show S.toSubmodule ≠ ⊥ from fun e => hs (Subrepresentation.toSubmodule_injective e))
  have all : restricted F.ref ≤ F.lifted S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,hy,rfl⟩
    by_contra he
    have mem : x.val ∈ restricted y := by rw [restricted_congr hy]; exact x.property
    obtain ⟨s,hs'⟩ := exists_off y mem
    exact ne (Subtype.ext (stable_zero y _ (F.stable_all S h) he s _ hs' ⟨x,hx,rfl⟩))
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.eq_top_iff'.mpr
  intro z
  obtain ⟨u,hu,e⟩ := all z.property
  exact (show u = z from Subtype.ext e) ▸ hu

theorem smooth_action (x : restricted F.ref) :
    ∀ᶠ g in 𝓝 (1 : Gf K), F.action g x = x :=
  (F.smooth_full x.val x.property).mono fun _ h => Subtype.ext h

end Factors
end JSP1038.FiniteTensor
#print axioms JSP1038.FiniteTensor.Factors.irreducible
#print axioms JSP1038.FiniteTensor.Factors.smooth_action
