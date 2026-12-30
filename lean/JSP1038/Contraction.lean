import JSP1038.Resolution

-- constantterm/gln 9924a353, Apache 2.0, see GLN-LICENSE and SOURCES.md.
-- DualComplex.lean lines 463–558 with reduced imports.
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace JSP1038LocalDeRham
namespace ContractionAcyclic
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem contract_zero {k : ℕ} (a : Γ) (g : Fin (k + 1) → Γ) :
    Fin.contractNth (0 : Fin (k + 2)) (· * ·) (Fin.cons a g : Fin (k + 2) → Γ) =
      Fin.cons (a * g 0) (fun i => g i.succ) := by
  funext m
  refine Fin.cases ?_ (fun m' => ?_) m
  · simp [Fin.contractNth]
  · simp [Fin.contractNth]

theorem contract_succ {k : ℕ} (a : Γ) (g : Fin (k + 1) → Γ) (j : Fin (k + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons a g : Fin (k + 2) → Γ) =
      Fin.cons a (Fin.contractNth j (· * ·) g) := by
  funext m
  refine Fin.cases ?_ (fun m' => ?_) m
  · simp [Fin.contractNth]
  · have e : (Fin.castSucc m'.succ : Fin (k + 2)) = (Fin.castSucc m').succ := rfl
    simp [Fin.contractNth, e]

theorem sigma_sign (M : Rep.{0} T Γ) (σ : (Γ → M) →+ M) (n : ℕ) (F : Γ → M) :
    σ (fun γ => (-1 : T) ^ n • F γ) = (-1 : T) ^ n • σ F := by
  rcases neg_one_pow_eq_or T n with h | h
  · simp [h]
  · rw [h]
    have : (fun γ => (-1 : T) • F γ) = -F := by funext γ; simp
    rw [this, map_neg]; simp

theorem rho_inv (M : Rep.{0} T Γ) (γ : Γ) (v : M) : M.ρ γ (M.ρ γ⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

theorem hom_eq (M : Rep.{0} T Γ) (σ : (Γ → M) →+ M)
    (h1 : ∀ (F : Γ → M) γ₀, σ (fun γ => M.ρ γ₀ (F (γ₀⁻¹ * γ))) = M.ρ γ₀ (σ F))
    (h2 : ∀ v, σ (fun _ => v) = v) (k : ℕ) (c : (Fin (k + 1) → Γ) → M)
    (hc : inhomogeneousCochains.d M (k + 1) c = 0) :
    inhomogeneousCochains.d M k
      (fun g' => σ (fun γ => M.ρ γ (c (Fin.cons γ⁻¹ g')))) = c := by
  funext g
  have key : ∀ γ : Γ, c g = M.ρ γ (c (Fin.cons (γ⁻¹ * g 0) (fun i => g i.succ))) +
      ∑ j : Fin (k + 1), (-1 : T) ^ ((j : ℕ) + 1) • M.ρ γ (c (Fin.cons γ⁻¹ (Fin.contractNth j (· * ·) g))) := by
    intro γ
    have e := congr_fun hc (Fin.cons γ⁻¹ g)
    simp only [inhomogeneousCochains.d_hom_apply] at e
    have t : (fun i => (Fin.cons γ⁻¹ g : Fin (k + 2) → Γ) (Fin.succ i)) = g := by funext i; simp
    rw [Fin.sum_univ_succ, contract_zero] at e
    simp only [contract_succ, Fin.cons_zero, t] at e
    have e2 := congrArg (M.ρ γ) e
    simp only [map_add, map_sum, map_smul] at e2
    simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_one, pow_succ (-1 : T) (_ + 1), mul_neg_one, neg_smul, one_smul, Finset.sum_neg_distrib] at e2
    have e3 := e2.trans (map_zero (M.ρ γ))
    rw [rho_inv] at e3
    have e4 := eq_neg_of_add_eq_zero_left e3
    rw [e4, neg_add, neg_neg, neg_neg]
  have s2 : σ (fun _ => c g) = c g := h2 _
  simp only [inhomogeneousCochains.d_hom_apply]
  have a1 : M.ρ (g 0) (σ fun γ => M.ρ γ (c (Fin.cons γ⁻¹ fun i => g i.succ))) =
      σ (fun γ => M.ρ γ (c (Fin.cons (γ⁻¹ * g 0) fun i => g i.succ))) := by
    rw [← h1]
    congr 1
    funext γ
    rw [← Module.End.mul_apply, ← map_mul]
    simp [mul_inv_rev]
  rw [a1]
  simp_rw [← sigma_sign]
  rw [← map_sum, ← map_add, ← s2]
  congr 1
  funext γ
  simp only [Pi.add_apply, Finset.sum_apply]
  exact (key γ).symm

theorem acyc_core (M : Rep.{0} T Γ) (σ : (Γ → M) →+ M)
    (h1 : ∀ (F : Γ → M) γ₀, σ (fun γ => M.ρ γ₀ (F (γ₀⁻¹ * γ))) = M.ρ γ₀ (σ F))
    (h2 : ∀ v, σ (fun _ => v) = v) (k : ℕ) (x : groupCohomology M (k + 1)) : x = 0 := by
  induction x using groupCohomology_induction_on with
  | h z =>
    have hc : inhomogeneousCochains.d M (k + 1) (iCocycles M (k + 1) z) = 0 := by
      have e1 := ConcreteCategory.congr_hom ((groupCohomology.inhomogeneousCochains M).iCycles_d (k + 1) (k + 2)) z
      simpa [CochainComplex.of.d] using! e1
    have hb := hom_eq M σ h1 h2 k _ hc
    have hz : z = toCocycles M k (k + 1) (fun g' => σ (fun γ => M.ρ γ ((iCocycles M (k + 1) z) (Fin.cons γ⁻¹ g')))) := by
      apply (ModuleCat.mono_iff_injective (iCocycles M (k + 1))).1 inferInstance
      have e1 := ConcreteCategory.congr_hom ((groupCohomology.inhomogeneousCochains M).toCycles_i k (k + 1)) (fun g' => σ (fun γ => M.ρ γ ((iCocycles M (k + 1) z) (Fin.cons γ⁻¹ g'))))
      refine hb.symm.trans (Eq.trans ?_ (Eq.symm (show _ = _ from e1)))
      rw [inhomogeneousCochains.d_def]
    rw [hz]
    exact ConcreteCategory.congr_hom ((groupCohomology.inhomogeneousCochains M).toCycles_comp_homologyπ k (k + 1)) _

end ContractionAcyclic
end JSP1038LocalDeRham
end
end
