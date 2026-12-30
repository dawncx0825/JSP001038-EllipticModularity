import AmbientFrame

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

def gramMap (a : Ambient K) : Ambient K := fun v => form (a v)

def radius (a : Mat) : ℝ := Real.sqrt (a 0 0).re
def altitude (a : Mat) : ℝ := Real.sqrt a.det.re / radius a
def offset (a : Mat) : ℂ := a 1 0 / (radius a : ℂ)

variable (w : InfinitePlace K)
def gramCoords (a : Ambient K) : Space w :=
  (fun v => Real.log (radius (a v.val) / radius (a w)),
   fun v => Real.log (altitude (a v) / radius (a w)),
   fun v => (offset (a v) / radius (a w)).re,
   fun v => (offset (a v.val) / radius (a w)).im)

def ambientPos (a : Ambient K) := gramCoords w (gramMap a)

theorem altitude_form (a : Mat) : altitude (form a) = height a := by
  rw [altitude,form_det,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]
  rfl

omit [NumberField K] in
theorem ambient_eval (g : Gi K) : ambientPos w (raw g) = position w g := by
  simp only [ambientPos,gramCoords,gramMap,raw,altitude_form]
  rfl

omit [NumberField K] in
theorem gramMap_one : gramMap (1 : Ambient K) = 1 := by
  funext v
  simp [gramMap,form]

omit [NumberField K] in
theorem gramMap_mul (a b : Ambient K) (v : InfinitePlace K) :
    gramMap (a*b) v = a v * gramMap b v * (a v)ᴴ := mul_form _ _

theorem gramMap_smooth : ContDiff ℝ ∞ (gramMap (K := K)) := by
  apply contDiff_pi.mpr
  intro v
  refine contDiff_pi.mpr (fun i => contDiff_pi.mpr fun j => ?_)
  change ContDiff ℝ ∞ (fun a : Ambient K => form (a v) i j)
  simp only [form,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
  exact .sum (fun k _ => (entry v i k).contDiff.mul
    (Complex.conjCLE.contDiff.comp (entry v j k).contDiff))

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.ambient_eval
#print axioms JSP1038.Flat.Triangle.gramMap_smooth
