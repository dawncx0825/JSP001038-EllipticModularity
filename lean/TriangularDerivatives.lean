import TriangularSmooth

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

variable (g : Gi K) (e : Tag K) (v : InfinitePlace K)

theorem form_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ (fun s : Space w => form (transform w g e v s) i j) := by
  simp only [form,mul_apply,conjTranspose_apply,Complex.star_def]
  exact .sum fun k _ => (transformed w g e v i k).mul
    (Complex.conjCLE.contDiff.comp (transformed w g e v j k))

theorem len_smooth :
    ContDiff ℝ ∞ (fun s : Space w => len (transform w g e v s)) := by
  apply (Complex.reCLM.contDiff.comp (form_smooth w g e v 0 0)).sqrt
  intro s
  exact (Real.sqrt_pos.mp (len_pos (eval_det v (g * sectionAt w e s)))).ne'

theorem off_smooth :
    ContDiff ℝ ∞ (fun s : Space w => off (transform w g e v s)) := by
  simp only [off,div_eq_mul_inv,← Complex.ofReal_inv]
  exact (form_smooth w g e v 1 0).mul (Complex.ofRealCLM.contDiff.comp
    ((len_smooth w g e v).inv (fun s => (len_pos (Adelic.eval_det v (g * sectionAt w e s))).ne')))

theorem height_smooth :
    ContDiff ℝ ∞ (fun s : Space w => height (transform w g e v s)) := by
  have h : ContDiff ℝ ∞ (fun s => (transform w g e v s).det) := by
    simp only [det_fin_two]
    exact ((transformed w g e v 0 0).mul (transformed w g e v 1 1)).sub
      ((transformed w g e v 0 1).mul (transformed w g e v 1 0))
  exact (h.norm ℝ (fun s => Adelic.eval_det v (g * sectionAt w e s))).div (len_smooth w g e v)
    (fun s => (len_pos (Adelic.eval_det v (g * sectionAt w e s))).ne')

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.len_smooth
#print axioms JSP1038.Flat.Triangle.off_smooth
#print axioms JSP1038.Flat.Triangle.height_smooth
