import Mathlib

noncomputable section
namespace JSP1038.Flat
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Type} [Fintype I]

theorem finite_continuous (a : MultilinearMap ℝ (fun _ : I => E) ℂ) : Continuous a := by
  let b := Module.finBasis ℝ E
  let c := fun (k : Fin (Module.finrank ℝ E)) => (b.coord k).toContinuousLinearMap
  have expand (v : I → E) : a v =
      ∑ p : I → Fin (Module.finrank ℝ E), (∏ i, c (p i) (v i)) • a (fun i => b (p i)) := by
    have e : v = fun i => ∑ k, c k (v i) • b k := funext fun i => (b.sum_repr (v i)).symm
    conv => lhs; rw [e]
    rw [a.map_sum (fun i k => c k (v i) • b k)]
    exact Finset.sum_congr rfl fun p _ => a.map_smul_univ (fun i => c (p i) (v i)) (fun i => b (p i))
  rw [show ⇑a = _ from funext expand]
  exact continuous_finsetSum _ fun p _ => (continuous_finsetProd _ fun i _ =>
    (c (p i)).continuous.comp (continuous_apply i)).smul continuous_const

def makeContinuous (a : E [⋀^I]→ₗ[ℝ] ℂ) : E [⋀^I]→L[ℝ] ℂ :=
  ⟨⟨a.toMultilinearMap,finite_continuous a.toMultilinearMap⟩,a.map_eq_zero_of_eq'⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

def toReal (a : V [⋀^I]→ₗ[ℂ] ℂ) : V [⋀^I]→ₗ[ℝ] ℂ :=
  ⟨a.toMultilinearMap.restrictScalars ℝ,a.map_eq_zero_of_eq'⟩

end JSP1038.Flat
#print axioms JSP1038.Flat.finite_continuous
#print axioms JSP1038.Flat.makeContinuous
