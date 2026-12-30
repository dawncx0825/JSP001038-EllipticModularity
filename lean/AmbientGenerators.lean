import AmbientParameters

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K)
theorem span_parameters {B : Type} (u : B → Parameters K)
    (center : ∀ v, spike v 1 1 0 ∈ Set.range u)
    (split : ∀ v, spike v 1 (-1) 0 ∈ Set.range u)
    (cross : ∀ v, spike v 0 0 2 ∈ Set.range u)
    (skew : ∀ v, v.IsComplex → spike v 0 0 (-2 * Complex.I) ∈ Set.range u) :
    Submodule.span ℝ (Set.range (projectTangent w ∘ (selfVector ∘ u))) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (projectTangent w ∘ (selfVector ∘ u)))
  have a (p : Parameters K) (h : p ∈ Set.range u) : coordsLin w p ∈ S := by
    obtain ⟨b,rfl⟩ := h
    exact Submodule.subset_span ⟨b,project_self w _⟩
  have d (v : InfinitePlace K) : coordsLin w (spike v 0 0 (-2 * Complex.I)) ∈ S := by
    by_cases h : v.IsReal
    · rw [imag_zero w v h]; exact S.zero_mem
    · exact a _ (skew v (by simpa using h))
  apply top_unique
  intro s _
  obtain ⟨p,rfl⟩ := coordsLin_onto w s
  rw [← params_sum p,map_sum]
  apply S.sum_mem
  intro v _
  rw [local_combination]
  simp only [map_add,map_smul]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ (a _ (center v)))
    (S.smul_mem _ (a _ (split v)))) (S.smul_mem _ (a _ (cross v)))) (S.smul_mem _ (d v))

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.span_parameters
