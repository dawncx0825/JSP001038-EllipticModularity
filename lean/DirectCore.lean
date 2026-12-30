import ArtinConjecture.AllFieldsProofs.EveryField.CuspidalBalanced.PadicComplexIsomorphism
import Results.Clauses.AbelianVarieties.Modularity.Statement
import Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps
import JSP1038.Tate

/-! The coefficient isomorphism and dual irreducibility need only gln's cardinal
calculation and Faltings, without the rest of the abelian-variety bundle. -/
noncomputable section
open Matrix MainClauses.AbelianCuspForms

namespace JSP1038.Direct
open MainClauses.ArithmeticGeometry.AbelianModularity
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

def abelian (E : Curve K) : AbelianVariety K where
  X := E.X

omit [NumberField K] in
theorem rank_one (E : Curve K) (g : ℕ) (dim : topologicalKrullDim (abelian E).X.left = g) :
    g = 1 := by
  change topologicalKrullDim E.X.left = g at dim
  rw [E.dimension] at dim
  exact_mod_cast dim.symm

/-- The complete invariant-subspace test for gln's actual IsTate, with arbitrary
coordinate reindexing. Only the Faltings input is used here. -/
theorem isTate_dual_irreducible (facts : Faltings)
    (E : Curve K) (he : integralEnd E) {n : ℕ} (hn : 0 < n)
    (r : GaloisGroup K →* GL (Fin n) (PadicAlgCl ℓ)) (hr : IsTate (abelian E) r) :
    0 < n ∧ ∀ W : Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ),
      (∀ g : GaloisGroup K, ∀ x ∈ W, ((r g)⁻¹).valᵀ *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  obtain ⟨T,hT,mat⟩ := hr
  subst n
  refine ⟨hn,?_⟩
  intro W stable
  let S := TateModuleCoordinates.toModule T
  have F := facts K (abelian E) ℓ T.N (toRep T.ρ) S
  apply curve_dual_absolute E he T.p T.ker (toRep T.ρ) F.1 F.2
    (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) W
  intro g x hx
  have st := stable g x hx
  rw [← map_inv, mat] at st
  change (((T.ρ g⁻¹).val.toLin'.toMatrix').map _)ᵀ *ᵥ x ∈ W
  rw [LinearMap.toMatrix'_toLin']
  exact st
end JSP1038.Direct

namespace JSP1038.Direct
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity (IsTate)
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K]


theorem semisimple_of_irred {G E : Type} [Group G] [Field E] {n : ℕ}
    {τ : G →* GL (Fin n) E} (h : IsIrreducible τ) : IsSemisimple τ := by
  intro W hw
  rcases h.2 W hw with rfl|rfl
  · exact ⟨⊤,fun _ _ _ => Submodule.mem_top,isCompl_bot_top⟩
  · refine ⟨⊥,?_,isCompl_top_bot⟩
    intro g v hv
    change v = 0 at hv
    rw [hv,Matrix.mulVec_zero]
    exact Submodule.zero_mem _

theorem untwisted_parameter {W : Type} (d : W → ℤ)
    (R P : W → Matrix (Fin 2) (Fin 2) ℂ) (N M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∃ X : GL (Fin 2) ℂ, M * X.val = X.val * N ∧
      ∀ w, P w * X.val = X.val * (R w * ((1 : GL (Fin 2) ℂ) ^ d w).val)) :
    ∃ X : GL (Fin 2) ℂ, M * X.val = X.val * N ∧ ∀ w, P w * X.val = X.val * R w := by
  simpa only [_root_.one_zpow,Units.val_one,mul_one] using h


open Cardinal in
theorem coefficient_iso (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  have hp := ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B.mk_padicAlgCl p
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (aleph0_lt_continuum.trans_le hp.ge) (Cardinal.eq.mp (hp.trans mk_complex.symm))

end JSP1038.Direct
#print axioms JSP1038.Direct.coefficient_iso
#print axioms JSP1038.Direct.isTate_dual_irreducible
