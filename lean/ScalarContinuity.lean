import SmoothDilation

noncomputable section
namespace JSP1038.Direct
open Matrix NumberField InfinitePlace.Completion Realization.Model AutomorphicRepresentation Tangent
open scoped Classical ContDiff
set_option maxHeartbeats 520000
variable {K : Type} [Field K] [NumberField K]

-- Match the two subtype Fintypes in gln SmFin.smooth. Other gln imports
-- also register RP and CP instances with a different enumeration term.
local instance : Fintype {w : InfinitePlace K // w.IsReal} := @Subtype.fintype (InfinitePlace K)
  InfinitePlace.IsReal (fun _ => Classical.propDecidable _) (@InfinitePlace.fintype K _ _)
local instance : Fintype {w : InfinitePlace K // w.IsComplex} := @Subtype.fintype (InfinitePlace K)
  InfinitePlace.IsComplex (fun _ => Classical.propDecidable _) (@InfinitePlace.fintype K _ _)

theorem pathChart_continuous : Continuous (pathChart (K := K)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [pathChart,mixed_entry]
  apply Continuous.prodMk
  · apply continuous_pi
    intro v
    apply (isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
    fun_prop
  · apply continuous_pi
    intro v
    apply (isometry_extensionEmbedding v.val).continuous.comp
    fun_prop

theorem continuous_scalar {f : Gi K → ℂ} (h : SmoothScalar f) : Continuous f := by
  obtain ⟨Φ,s,e⟩ := h
  have t : f = Φ ∘ pathChart := funext e
  rw [t]
  exact s.continuousOn.comp_continuous pathChart_continuous chart_regular

end JSP1038.Direct
#print axioms JSP1038.Direct.continuous_scalar
