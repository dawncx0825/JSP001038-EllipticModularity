import SinglePlace
import RealLowest
import ComplexDirections

/-! Single-place elements in the coordinates of the actual right quotient. -/
noncomputable section
namespace JSP1038.Direct
open Matrix NumberField NumberField.InfinitePlace.Completion Tangent Adelic Realization.Model
open AutomorphicRepresentation
open scoped Classical
set_option maxHeartbeats 4500000
variable {K : Type} [Field K] [NumberField K]

def atReal (w : Rv K) (k : SO) : Gi K :=
  singlePlace w.val (ringEquivRealOfIsReal w.property) (RealVector.asGL k)
def atComplex (w : Cv K) (k : UnitaryMatrices 2 ℂ) : Gi K :=
  singlePlace w.val (ringEquivComplexOfIsComplex w.property) k.val

theorem eval_real (w : Rv K) (k : SO) : evalArch w.val (atReal w k) = rotation k := by
  ext i j
  change extensionEmbedding w.val ((atReal w k w.val).val i j) = (k.val i j : ℂ)
  rw [← extensionEmbeddingOfIsReal_apply w.property,atReal,singlePlace,Function.update_self]
  exact congrArg Complex.ofReal ((ringEquivRealOfIsReal w.property).apply_symm_apply (k.val i j))

theorem eval_complex (w : Cv K) (k : UnitaryMatrices 2 ℂ) :
    evalArch w.val (atComplex w k) = k.val.val := by
  ext i j
  change extensionEmbedding w.val ((atComplex w k w.val).val i j) = _
  rw [atComplex,singlePlace,Function.update_self]
  exact (ringEquivComplexOfIsComplex w.property).apply_symm_apply _

omit [NumberField K] in
theorem eval_other (u v : InfinitePlace K) (h : v ≠ u) {𝕜 : Type} [RCLike 𝕜]
    (e : u.Completion ≃+* 𝕜) (g : GL (Fin 2) 𝕜) :
    evalArch v (singlePlace u e g) = 1 := by
  change ((singlePlace u e g v).val.map (extensionEmbedding v)) = _
  rw [singlePlace,Function.update_of_ne h]
  exact map_one (evalArch v)

theorem real_complex_ne (i : Rv K) (j : Cv K) : i.val ≠ j.val := by
  intro e
  have h := i.property
  rw [e] at h
  exact InfinitePlace.not_isReal_iff_isComplex.mpr j.property h

end JSP1038.Direct
#print axioms JSP1038.Direct.real_complex_ne
#print axioms JSP1038.Direct.eval_real
#print axioms JSP1038.Direct.eval_complex
#print axioms JSP1038.Direct.eval_other
