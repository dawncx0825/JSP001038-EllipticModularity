import SmoothDilation
import RealClosed
import ComplexJet

noncomputable section
namespace JSP1038.Direct
open Matrix NumberField InfinitePlace.Completion Realization.Model AutomorphicRepresentation Tangent
open scoped Classical ContDiff
set_option maxHeartbeats 3700000
variable {K : Type} [Field K] [NumberField K]

def coordR (w : Rv K) (k : Bool) (t : ℝ) : Gi K :=
  singlePlace w.val (ringEquivRealOfIsReal w.property) (RealVector.path (RealVector.axis k) t)
def coordC (w : Cv K) (k : Fin 3) (t : ℝ) : Gi K :=
  singlePlace w.val (ringEquivComplexOfIsComplex w.property) (ComplexVector.path k t)

theorem real_path (k : Bool) (i j : Fin 2) :
    Differentiable ℝ (fun t => (RealVector.path (RealVector.axis k) t).val i j) := by
  have h (t : ℝ) : (RealVector.path (RealVector.axis false) t).val = splitExp ℝ t :=
    exp_split real_law t
  have s (t : ℝ) : (RealVector.path (RealVector.axis true) t).val = hyper 1 1 t :=
    exp_cross real_law (one_mul 1) t
  cases k
  · fin_cases i <;> fin_cases j <;> simp [h,splitExp]
    fun_prop
  · fin_cases i <;> fin_cases j <;> simp [s,hyper,mid,gap] <;> fun_prop

theorem complex_path (k : Fin 3) (i j : Fin 2) :
    Differentiable ℝ (fun t => (ComplexVector.path k t).val i j) := by
  have h0 (t : ℝ) := (ComplexVector.which t).1
  have h1 (t : ℝ) := (ComplexVector.which t).2.1
  have h2 (t : ℝ) := (ComplexVector.which t).2.2
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [h0,h1,h2,hyper,splitExp,mid,gap] <;> fun_prop

theorem along_real {φ : AdelicFunction K 2} (a : IsAut φ) (g : GA K) (w : Rv K) (k : Bool) :
    Differentiable ℝ (fun t => φ (g * (toSlice (coordR w k t)).val)) := by
  apply along a
  · intro i j v
    by_cases h : v = w
    · subst v
      have eq (t : ℝ) : extensionEmbeddingOfIsReal w.property ((coordR w k t w.val).val i j) =
          (RealVector.path (RealVector.axis k) t).val i j := by
        rw [coordR,singlePlace,Function.update_self]
        exact (ringEquivRealOfIsReal w.property).apply_symm_apply _
      simp only [eq]
      exact real_path k i j
    · have n : v.val ≠ w.val := fun e => h (Subtype.ext e)
      simp only [coordR,singlePlace,Function.update_of_ne n]
      exact differentiable_const _
  · intro i j v
    simp only [coordR,singlePlace,Function.update_of_ne (real_complex_ne w v).symm]
    exact differentiable_const _

theorem along_complex {φ : AdelicFunction K 2} (a : IsAut φ) (g : GA K) (w : Cv K) (k : Fin 3) :
    Differentiable ℝ (fun t => φ (g * (toSlice (coordC w k t)).val)) := by
  apply along a
  · intro i j v
    simp only [coordC,singlePlace,Function.update_of_ne (real_complex_ne v w)]
    exact differentiable_const _
  · intro i j v
    by_cases h : v = w
    · subst v
      have eq (t : ℝ) : extensionEmbedding w.val ((coordC w k t w.val).val i j) =
          (ComplexVector.path k t).val i j := by
        rw [coordC,singlePlace,Function.update_self]
        exact (ringEquivComplexOfIsComplex w.property).apply_symm_apply _
      simp only [eq]
      exact complex_path k i j
    · have n : v.val ≠ w.val := fun e => h (Subtype.ext e)
      simp only [coordC,singlePlace,Function.update_of_ne n]
      exact differentiable_const _

end JSP1038.Direct
#print axioms JSP1038.Direct.along_real
#print axioms JSP1038.Direct.along_complex
