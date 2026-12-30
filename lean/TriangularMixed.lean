import TriangularInverse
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


open Flat.Triangle Adelic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Gi K}

theorem pathChart_smooth (h : RegularFamily g) :
    ContDiff ℝ ∞ (fun s => pathChart (g s)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [pathChart,mixed_entry]
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro v
    have e (s : E) : extensionEmbeddingOfIsReal v.property ((g s v.val).val i j) =
        (evalArch v.val (g s) i j).re := by
      change _ = (extensionEmbedding v.val ((g s v.val).val i j)).re
      rw [← extensionEmbeddingOfIsReal_apply v.property,Complex.ofReal_re]
    simp only [e]
    exact Complex.reCLM.contDiff.comp (h v.val i j)
  · exact contDiff_pi.mpr (fun v => h v.val i j)

theorem smooth_family {f : Gi K → ℂ} (h : SmoothScalar f) (a : RegularFamily g) :
    ContDiff ℝ ∞ (fun s => f (g s)) := by
  obtain ⟨Φ,s,e⟩ := h
  have t : f = Φ ∘ pathChart := funext e
  rw [t]
  exact contDiffOn_univ.mp (s.comp (pathChart_smooth a).contDiffOn
    (fun u _ => chart_regular (g u)))

end JSP1038.Direct
#print axioms JSP1038.Direct.smooth_family
