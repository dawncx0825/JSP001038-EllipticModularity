import AmbientGram

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

abbrev Parameters (K : Type) [Field K] :=
  (InfinitePlace K → ℝ) × (InfinitePlace K → ℝ) × (InfinitePlace K → ℂ)

variable (w : InfinitePlace K) (p : Parameters K)

def coordVector : Space w :=
  (fun v => p.1 v.val - p.1 w,fun v => p.2.1 v - p.1 w,
   fun v => (p.2.2 v).re,fun v => (p.2.2 v.val).im)

def triCurve (t : ℝ) : Ambient K := fun v =>
  tri (Real.exp (t * p.1 v))
    (t * Real.exp (t * p.1 w) * p.2.2 v) (Real.exp (t * p.2.1 v)) 1

def lowerVector : Ambient K := fun v =>
  !![(p.1 v : ℂ),0; p.2.2 v,(p.2.1 v : ℂ)]

def selfVector : Ambient K := fun v =>
  !![(p.1 v : ℂ),star (p.2.2 v)/2; p.2.2 v/2,(p.2.1 v : ℂ)]

omit [NumberField K] in
theorem triCurve_zero : triCurve w p 0 = 1 := by
  funext v
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triCurve,tri]

omit [NumberField K] in
theorem triCurve_pos (t : ℝ) : ambientPos w (triCurve w p t) = t • coordVector w p := by
  have e (v : InfinitePlace K) := tri_components (Real.exp_pos (t * p.1 v))
    (Real.exp_pos (t * p.2.1 v)) (t * Real.exp (t * p.1 w) * p.2.2 v) 1 norm_one
  have a (v : InfinitePlace K) : radius (gramMap (triCurve w p t) v) =
      Real.exp (t * p.1 v) := (e v).1
  have b (v : InfinitePlace K) : altitude (gramMap (triCurve w p t) v) =
      Real.exp (t * p.2.1 v) := (altitude_form _).trans (e v).2.2.1
  have c (v : InfinitePlace K) : offset (gramMap (triCurve w p t) v) =
      t * Real.exp (t * p.1 w) * p.2.2 v := (e v).2.1
  have k := Complex.ofReal_ne_zero.mpr (Real.exp_pos (t * p.1 w)).ne'
  have z (v : InfinitePlace K) : offset (gramMap (triCurve w p t) v) /
      (radius (gramMap (triCurve w p t) w) : ℂ) = t * p.2.2 v := by
    rw [c,a]; field_simp
  simp only [ambientPos,gramCoords,coordVector,z]
  apply Prod.ext
  · funext v; simp [a,← Real.exp_sub,mul_sub]
  apply Prod.ext
  · funext v; simp [a,b,← Real.exp_sub,mul_sub]
  apply Prod.ext <;> funext v <;> simp

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.triCurve_pos
