import DecayAlternating
import ExteriorTest

noncomputable section
namespace JSP1038.Decay.Scale
open Flat
open scoped Classical
variable {I J : Type} {T : Scale I} {E : Type} [NormedAddCommGroup E]

theorem grows.pi [Fintype J] {a : I → J → E} (h : ∀ j, T.grows fun i => a i j) :
    T.grows a := by
  have k (j : J) : T.grows fun i => ‖a i j‖ := (h j).mono fun _ => (norm_norm _).le
  refine (grows.sum k Finset.univ).mono fun i => ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
    fun j => Finset.single_le_sum (f := fun j => ‖a i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

variable [NormedSpace ℝ E] {n : ℕ}

theorem grows.detect [Fintype J] {v : J → E} (g : Submodule.span ℝ (Set.range v) = ⊤)
    {a : I → Coeff E n} (h : ∀ s : Fin n → J, T.grows fun i => a i (v ∘ s)) :
    T.grows a := by
  let L : Coeff E n →ₗ[ℝ] ((Fin n → J) → ℂ) :=
    { toFun := fun u s => u (v ∘ s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have m : LinearMap.ker L = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun u e => exterior_detect g (fun s => congrFun e s)
  obtain ⟨P,k⟩ := LinearMap.exists_leftInverse_of_injective L m
  have d : T.grows fun i => L (a i) := grows.pi (a := fun i => L (a i)) h
  have q := (T.const P.toContinuousLinearMap).apply d
  have o (i) : P.toContinuousLinearMap (L (a i)) = a i := LinearMap.congr_fun k _
  simpa only [o] using q

end JSP1038.Decay.Scale
#print axioms JSP1038.Decay.Scale.grows.detect
