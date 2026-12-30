import AmbientProjection
import AxisWeight

noncomputable section
namespace JSP1038.Direct
open Matrix NumberField InfinitePlace.Completion Realization.Model Adelic Tangent
open Flat.Triangle
open scoped Classical ComplexConjugate Matrix.Norms.Elementwise
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K]

theorem eval_coordR (v : Rv K) (j : Bool) (t : ℝ) :
    evalArch v.val (coordR v j t) =
      if j then hyper (1 : ℂ) 1 t else splitExp ℂ t := by
  have e : evalArch v.val (coordR v j t) =
      Complex.ofRealHom.mapMatrix (RealVector.path (RealVector.axis j) t).val := by
    ext i k
    change extensionEmbedding v.val ((coordR v j t v.val).val i k) =
      ((RealVector.path (RealVector.axis j) t).val i k : ℂ)
    rw [← extensionEmbeddingOfIsReal_apply v.property,coordR,singlePlace,Function.update_self]
    exact congrArg Complex.ofReal ((ringEquivRealOfIsReal v.property).apply_symm_apply _)
  rw [e]
  cases j
  · have u : (RealVector.path (RealVector.axis false) t).val = splitExp ℝ t :=
      exp_split real_law t
    rw [u]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [splitExp]
  · have u : (RealVector.path (RealVector.axis true) t).val = hyper 1 1 t :=
      exp_cross real_law (one_mul 1) t
    rw [u]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [hyper]

theorem eval_coordC (v : Cv K) (j : Fin 3) (t : ℝ) :
    evalArch v.val (coordC v j t) = (ComplexVector.path j t).val := by
  ext i k
  change extensionEmbedding v.val ((coordC v j t v.val).val i k) = _
  rw [coordC,singlePlace,Function.update_self]
  exact (ringEquivComplexOfIsComplex v.property).apply_symm_apply _

theorem jet_exp : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ)) 1 0 := by
  simpa using (Real.hasDerivAt_exp 0).ofReal_comp

theorem jet_split (i j : Fin 2) : HasDerivAt (fun t => splitExp ℂ t i j) (splitH ℂ i j) 0 := by
  fin_cases i <;> fin_cases j <;> simp [splitExp,splitH,-Complex.ofReal_exp]
  · exact jet_exp
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp.ofReal_comp

theorem jet_hyper (u v : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t => hyper u v t i j) (cross u v i j) 0 := by
  fin_cases i <;> fin_cases j <;> simp [hyper,cross]
  · simpa using dmid.ofReal_comp
  · simpa using dgap.ofReal_comp.const_mul u
  · simpa using dgap.ofReal_comp.const_mul v
  · simpa using dmid.ofReal_comp

end JSP1038.Direct
#print axioms JSP1038.Direct.eval_coordR
#print axioms JSP1038.Direct.eval_coordC
#print axioms JSP1038.Direct.jet_split
#print axioms JSP1038.Direct.jet_hyper
