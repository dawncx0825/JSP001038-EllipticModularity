import TriangularLift

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

@[local fun_prop] theorem cast_smooth : ContDiff ℝ ∞ (Complex.ofReal) :=
  Complex.ofRealCLM.contDiff

theorem length_smooth (v : InfinitePlace K) :
    ContDiff ℝ ∞ (fun s : Space w => lengthAt w s v) := by
  by_cases h : v = w
  · simp [lengthAt,h]; exact contDiff_const
  · simp only [lengthAt,dite_eq_right h]
    fun_prop

theorem lower_smooth (v : InfinitePlace K) :
    ContDiff ℝ ∞ (fun s : Space w => lowerAt w s v) := by
  have e (s : Space w) : lowerAt w s v =
      (s.2.2.1 v : ℂ) + (if h : v.IsComplex then (s.2.2.2 ⟨v,h⟩ : ℂ) else 0) * Complex.I := by
    by_cases h : v.IsComplex <;> apply Complex.ext <;> simp [lowerAt,h]
  simp only [e]
  by_cases h : v.IsComplex
  · simp only [dite_eq_left h]; fun_prop
  · simp only [dite_eq_right h]; fun_prop

theorem entry_smooth (e : Tag K) (v : InfinitePlace K) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun s : Space w => matrix w e s v i j) := by
  have a := length_smooth w v
  have b := lower_smooth w v
  fin_cases i <;> fin_cases j <;> simp [matrix,tri,-Complex.ofReal_exp] <;> fun_prop

def transform (g : Gi K) (e : Tag K) (v : InfinitePlace K) (s : Space w) :=
  evalArch v (g * sectionAt w e s)

theorem transformed (g : Gi K) (e : Tag K) (v : InfinitePlace K) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun s : Space w => transform w g e v s i j) := by
  simp only [transform,map_mul,eval_section,mul_apply]
  exact .sum fun k _ => contDiff_const.mul (entry_smooth w e v k j)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.transformed
