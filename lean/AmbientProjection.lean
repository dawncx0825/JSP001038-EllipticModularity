import AmbientTriangular
import AmbientOrbit

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K) (p : Parameters K)

omit [NumberField K] in
theorem triCurve_jet : HasDerivAt (triCurve w p) (lowerVector p) 0 := by
  have e (r : ℝ) : HasDerivAt (fun t : ℝ => (Real.exp (t*r) : ℂ)) (r : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const r).exp.ofReal_comp
  have z (v : InfinitePlace K) : HasDerivAt
      (fun t : ℝ => (t : ℂ) * Real.exp (t * p.1 w) * p.2.2 v) (p.2.2 v) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul (e (p.1 w))).mul_const (p.2.2 v))
  apply raw_deriv
  intro v i j
  fin_cases i <;> fin_cases j <;> simp [triCurve,lowerVector,tri,-Complex.ofReal_exp]
  · exact e _
  · exact hasDerivAt_const _ _
  · exact z v
  · exact e _

omit [NumberField K] in
theorem self_adj : adj (selfVector p) = selfVector p := by
  funext v
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj,selfVector]

theorem same_gram_deriv :
    fderiv ℝ gramMap 1 (selfVector p) = fderiv ℝ gramMap 1 (lowerVector p) := by
  erw [gram_deriv,gram_deriv,self_adj]
  funext v
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj,selfVector,lowerVector]

theorem project_self : projectTangent w (selfVector p) = coordVector w p := by
  have e : projectTangent w (selfVector p) = projectTangent w (lowerVector p) := by
    have h : DifferentiableAt ℝ (gramCoords w) (gramMap 1) := by
      rw [← raw_one]
      exact (coords_smooth w 1).differentiableAt (by simp)
    unfold projectTangent ambientPos
    change fderiv ℝ (gramCoords w ∘ gramMap) 1 _ = fderiv ℝ (gramCoords w ∘ gramMap) 1 _
    erw [fderiv_comp _ h (gramMap_smooth.differentiable (by simp) _),
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,same_gram_deriv]
    rfl
  have h : HasFDerivAt (ambientPos w) (projectTangent w) (triCurve w p 0) := by
    rw [triCurve_zero,projectTangent,← raw_one]
    exact ((ambient_smooth w 1).differentiableAt (by simp)).hasFDerivAt
  have d := h.comp_hasDerivAt 0 (triCurve_jet w p)
  simp only [Function.comp_def,triCurve_pos] at d
  exact e.trans ((d.unique ((hasDerivAt_id' (0 : ℝ)).smul_const (coordVector w p))).trans
    (one_smul _ _))

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.self_adj
#print axioms JSP1038.Flat.Triangle.project_self
