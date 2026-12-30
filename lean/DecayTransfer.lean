import Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay

noncomputable section
namespace JSP1038.Decay
open AutomorphicRepComparison AutomorphicRepresentationsGL NumberField
open RankinSelbergTheory (IsSmoothBoundedCuspidal)
open scoped Classical
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K]

theorem twist (π : Cusp K (Fin 2)) :
    ∃ y : ℝ, ∀ φ ∈ fin π, IsSmoothBoundedCuspidal
      (fun g => (abI (adelicDet g) : ℂ) ^ (y : ℂ) * φ g) := by
  have p : 0 < 2 := by decide
  obtain ⟨m,z,_⟩ := u5 u1 u2 u4 twP K 2 p π
  obtain ⟨om,h⟩ := d0 K 2 p (fin π) m.1 (fun f k => ⟨(m.2 f k).1,z f k⟩)
  obtain ⟨y,k⟩ := (twP K 2 p 0 (fin π)).2.2 om m.1.2.1 h
  have e := (u1 K 2 p π).2.2.2.2 y
  rw [← e] at k
  have a := (u5 u1 u2 u4 twP K 2 p _).2.2.mpr k
  refine ⟨y,fun f l => ?_⟩
  apply u2 K 2 p _ a
  rw [← (u1 K 2 p _).1]
  rw [e]
  exact ⟨f,l,rfl⟩

abbrev equiv (K : Type) [Field K] [NumberField K] :
    RamanujanSelberg.G K 2 ≃ₜ* RamanujanSelberg.GK K 2 :=
  RamanujanSelberg.AdelicModelIsomorphism.e

theorem transfer (ρ : AutomorphicRepresentation.Rep K 2) (c : ρ.Cuspidal) :
    ∃ y : ℝ, ∀ φ ∈ ρ.V, IsSmoothBoundedCuspidal
      (fun g => (abI (adelicDet g) : ℂ) ^ (y : ℂ) * φ ((equiv K).symm g)) := by
  obtain ⟨π,_,e⟩ := dnR K 2 (equiv K)
    RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv ρ c
  obtain ⟨y,h⟩ := twist π
  refine ⟨y,fun φ p => ?_⟩
  rw [e] at p
  obtain ⟨ψ,k,rfl⟩ := p
  have q : ∀ g, LinearMap.funLeft ℂ ℂ (equiv K) ψ ((equiv K).symm g) = ψ g :=
    fun g => congrArg ψ ((equiv K).apply_symm_apply g)
  simp only [q]
  exact h ψ k

end JSP1038.Decay
#print axioms JSP1038.Decay.twist
#print axioms JSP1038.Decay.transfer
