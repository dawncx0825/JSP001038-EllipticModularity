import TriangularVelocity

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

def velocity (v : InfinitePlace K) (s : Space w) : Mat :=
  let d : ℂ := (firstLog w v s : ℂ) - (secondLog w v s : ℂ)
  !![d, star (lowerMap w v s); lowerMap w v s, -d]

omit [NumberField K] in
theorem shape_formula (v : InfinitePlace K) (s : Space w) :
    shape w v s =
      let a := (lengthAt w s v : ℂ)
      let b := (Real.exp (secondLog w v s) : ℂ)
      let z := lowerMap w v s
      (a*b)⁻¹ • !![a*a, a*star z; z*a, z*star z+b*b] := by
  have e : (tag (1 : Gi K)).val v = 1 := by simp [tag,phase,orient]
  ext i j
  simp only [shape,form,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [matrix,e,tri,lowerMap,secondLog,-Complex.ofReal_exp]

theorem shape_jet (v : InfinitePlace K) {f : ℝ → Space w} {s : Space w}
    (hf : HasDerivAt f s 0) (h : f 0 = 0) (i j : Fin 2) :
    HasDerivAt (fun t => shape w v (f t) i j) (velocity w v s i j) 0 := by
  have a := first_jet w v hf h
  have b := second_jet w v hf h
  have z := line_jet w (lowerMap w v) hf
  have e : lengthAt w 0 v = 1 := by rw [lengthAt]; split <;> simp
  have r := (a.mul b).inv (by simp [e,h])
  simp only [shape_formula,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j
  · refine (r.mul (a.mul a)).congr_deriv ?_
    simp [velocity,e,h]; ring
  · refine (r.mul (a.mul z.star)).congr_deriv ?_
    simp [velocity,e,h]
  · refine (r.mul (z.mul a)).congr_deriv ?_
    simp [velocity,e,h]
  · refine (r.mul ((z.mul z.star).add (b.mul b))).congr_deriv ?_
    simp [velocity,e,h]; ring

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.shape_formula
#print axioms JSP1038.Flat.Triangle.shape_jet
