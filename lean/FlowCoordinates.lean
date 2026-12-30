import CentralFlow
import SmoothEvaluation
import CompactCoordinates

noncomputable section
namespace JSP1038.Direct
open Matrix NumberField InfinitePlace.Completion Realization.Model AutomorphicRepresentation Tangent
open scoped Classical ContDiff
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [NumberField K]
def pathR (w : Rv K) (t : ℝ) : Gi K :=
  singlePlace w.val (ringEquivRealOfIsReal w.property) (flow ℝ t)
def pathC (w : Cv K) (t : ℝ) : Gi K :=
  singlePlace w.val (ringEquivComplexOfIsComplex w.property) (flow ℂ t)

theorem eval_pathR (w : Rv K) (t : ℝ) :
    Adelic.evalArch w.val (pathR w t) = (Real.exp t : ℂ) • (1 : Mat) := by
  have e : Adelic.evalArch w.val (pathR w t) = Complex.ofRealHom.mapMatrix (flow ℝ t).val := by
    ext i j
    change extensionEmbedding w.val ((pathR w t w.val).val i j) = ((flow ℝ t).val i j : ℂ)
    rw [← extensionEmbeddingOfIsReal_apply w.property,pathR,singlePlace,Function.update_self]
    exact congrArg Complex.ofReal ((ringEquivRealOfIsReal w.property).apply_symm_apply _)
  rw [e,flow_val real_law,smul_one_eq_diagonal]
  ext i j
  by_cases h : i = j <;> simp [h]

theorem eval_pathC (w : Cv K) (t : ℝ) :
    Adelic.evalArch w.val (pathC w t) = (Real.exp t : ℂ) • (1 : Mat) := by
  have e : Adelic.evalArch w.val (pathC w t) = (flow ℂ t).val := by
    ext i j
    change extensionEmbedding w.val ((pathC w t w.val).val i j) = _
    rw [pathC,singlePlace,Function.update_self]
    exact (ringEquivComplexOfIsComplex w.property).apply_symm_apply _
  rw [e,flow_val complex_law,smul_one_eq_diagonal]
  rfl

end JSP1038.Direct
#print axioms JSP1038.Direct.eval_pathR
#print axioms JSP1038.Direct.eval_pathC
