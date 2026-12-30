import DecayTransfer

noncomputable section
namespace JSP1038.Decay
open AutomorphicRepComparison AutomorphicRepresentationsGL NumberField
open RankinSelbergTheory (IsSmoothBoundedCuspidal)
open scoped Classical
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K]

open RankinSelbergTheory

theorem rapid {φ : Fa K 2} (h : IsSmoothBoundedCuspidal φ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, ‖φ g‖ ≤ C * (Real.exp (-tG g) * mv g)^N := by
  obtain ⟨U,p,f⟩ := h.lev
  obtain ⟨k,C,r⟩ := A2.decay K 2 U N (by decide) p
  obtain ⟨B,b⟩ := h.bd k
  refine ⟨|C*B|+1,by positivity,fun g => ?_⟩
  have e : 0 < min 1 (min (dd g) (dd' g)) :=
    lt_min one_pos (lt_min (normalizedMinimalVector_pos _) (dd'_pos _))
  refine (r φ B h f b g).trans ?_
  rw [← normalizedMinimalVector_eq]
  exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (pow_le_pow_left₀ e.le ((min_le_right _ _).trans (min_le_left _ _)) _)
    (pow_nonneg e.le _) (by positivity)

theorem rapid_adelic (ρ : AutomorphicRepresentation.Rep K 2) (c : ρ.Cuspidal) :
    ∃ y : ℝ, ∀ φ ∈ ρ.V, ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ g : RamanujanSelberg.G K 2,
      ‖(ad (equiv K g) : ℂ) ^ (y : ℂ) * φ g‖ ≤
        C * (Real.exp (-tG (equiv K g)) * mv (equiv K g))^N := by
  obtain ⟨y,h⟩ := transfer ρ c
  refine ⟨y,fun φ p N => ?_⟩
  obtain ⟨C,q,r⟩ := rapid (h φ p) N
  refine ⟨C,q,fun g => ?_⟩
  simpa only [ContinuousMulEquiv.symm_apply_apply] using! r (equiv K g)

end JSP1038.Decay
#print axioms JSP1038.Decay.rapid
#print axioms JSP1038.Decay.rapid_adelic
