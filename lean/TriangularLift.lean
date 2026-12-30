import TriangularSpace

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] (w : InfinitePlace K)

theorem phase_fixed (e : Tag K) (v : InfinitePlace K) : conj (e.val v) = e.val v := by
  obtain ⟨g,h⟩ := e.property
  rw [← h]
  change conj (orient v g) = _
  rcases orient_sign v g with ht|ht <;> simp [phase,ht]

theorem lower_real (s : Space w) (v : InfinitePlace K) (h : v.IsReal) :
    conj (lowerAt w s v) = lowerAt w s v := by
  have k : ¬ v.IsComplex := by simpa using h
  apply Complex.ext <;> simp [lowerAt,k]

theorem real_matrix (e : Tag K) (v : InfinitePlace K) (s : Space w) (i j : Fin 2)
    (h : v.IsReal) : conj (matrix w e s v i j) = matrix w e s v i j := by
  fin_cases i <;> fin_cases j <;> simp [matrix,tri,-Complex.ofReal_exp,phase_fixed,lower_real _ _ _ h]

def sectionAt (e : Tag K) (s : Space w) : Gi K := fun v =>
  liftGL v (fun y => matrix w e y v) (real_matrix w e v) (fun t => matrix_det w e t v) s

theorem eval_section (e : Tag K) (s : Space w) (v : InfinitePlace K) :
    evalArch v (sectionAt w e s) = matrix w e s v :=
  lift_eq v _ (real_matrix w e v) s

theorem tri_components {l h : ℝ} (a : 0 < l) (b : 0 < h) (z e : ℂ) (he : ‖e‖ = 1) :
    len (tri l z h e) = l ∧ off (tri l z h e) = z ∧
    height (tri l z h e) = h ∧
    (tri l z h e).det / (‖(tri l z h e).det‖ : ℂ) = e := by
  have t : len (tri l z h e) = l := by
    simp [len,form,tri,mul_apply,Fin.sum_univ_two,← sq]
    rw [← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq a.le]
  have n : ‖(tri l z h e).det‖ = l * h := by
    rw [tri_det,norm_mul,norm_mul,he,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos a,abs_of_pos b]
  refine ⟨t,?_,?_,?_⟩
  · rw [off,t]
    simp [form,tri,mul_apply,Fin.sum_univ_two,Complex.ofReal_ne_zero.mpr a.ne']
  · rw [height,t,n,mul_div_cancel_left₀ _ a.ne']
  · rw [n,tri_det,Complex.ofReal_mul,← mul_assoc]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr a.ne')
      (Complex.ofReal_ne_zero.mpr b.ne'))

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.eval_section
#print axioms JSP1038.Flat.Triangle.tri_components
