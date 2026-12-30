import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
open Matrix Module Representation
open scoped MonoidAlgebra
noncomputable section
namespace JSP1038
set_option maxHeartbeats 800000
variable {k L Γ : Type} [Field k] [Field L] [Group Γ] {n : ℕ}
local notation "T" => Fin n → k

/-- Jacobson density over the ground field avoids descent of invariant subspaces. -/
theorem full_image (ρ : Representation k Γ (T)) (ss : ρ.IsSemisimpleRepresentation)
    (sc : ∀ u : End k (T), (∀ g, Commute (ρ g) u) → ∃ c : k, ∀ x, u x = c • x)
    (f : End k (T)) : ∃ a : k[Γ], ρ.asAlgebraHom a = f := by
  classical
  let := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ss
  let F : End (End k[Γ] ρ.asModule) ρ.asModule :=
    { toFun := fun x => ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv x))
      map_add' := by intros; simp
      map_smul' := by
        intro b x
        let u := (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm b
        obtain ⟨c,hc⟩ := sc u.toLinearMap (fun g =>
          LinearMap.ext fun v => (IntertwiningMap.isIntertwining ρ ρ u g v).symm)
        change f (u.toLinearMap (ρ.asModuleEquiv x)) = u.toLinearMap (f (ρ.asModuleEquiv x))
        rw [hc, hc, map_smul] }
  let B := Pi.basisFun k (Fin n)
  obtain ⟨a,ha⟩ := jacobson_density F (Finset.univ.image fun i => ρ.asModuleEquiv.symm (B i))
  refine ⟨a, B.ext fun i => ?_⟩
  exact (ha _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).symm

/-- This matrix condition uses inverse transpose, including after scalar extension. -/
theorem dual_absolute (ρ : Representation k Γ (T)) (ss : ρ.IsSemisimpleRepresentation)
    (sc : ∀ u : End k (T), (∀ g, Commute (ρ g) u) → ∃ c : k, ∀ x, u x = c • x)
    (ι : k →+* L) (W : Submodule L (Fin n → L))
    (stable : ∀ g : Γ, ∀ x ∈ W, ((LinearMap.toMatrix' (ρ g⁻¹)).map ι)ᵀ *ᵥ x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  have all (a : k[Γ]) (x : Fin n → L) (hx : x ∈ W) :
      ((LinearMap.toMatrix' (ρ.asAlgebraHom a)).map ι)ᵀ *ᵥ x ∈ W := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, Matrix.map_zero _ (map_zero ι), transpose_zero,
        zero_mulVec]; exact W.zero_mem
    | add a b ha hb =>
      rw [map_add, map_add, Matrix.map_add _ (map_add ι), transpose_add, add_mulVec]
      exact W.add_mem ha hb
    | single g c =>
      rw [asAlgebraHom_single, map_smul, Matrix.map_smulₛₗ ι ι c (map_mul ι c),
        transpose_smul, smul_mulVec]
      exact W.smul_mem _ (by simpa only [inv_inv] using stable g⁻¹ x hx)
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hne
  have basis (i : Fin n) : (Pi.basisFun L (Fin n)) i ∈ W := by
    obtain ⟨a,ha⟩ := full_image ρ ss sc (Matrix.single j i 1).toLin'
    have h := all a x hx
    rw [ha,LinearMap.toMatrix'_toLin', Matrix.map_single, map_one,
      transpose_single,single_mulVec,one_mul] at h
    have hi := W.smul_mem (x j)⁻¹ h
    convert hi using 1
    ext l
    by_cases hl : l = i
    · subst l; simp [hj]
    · simp [hl]
  apply top_unique
  rw [← (Pi.basisFun L (Fin n)).span_eq]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr basis)
end JSP1038
