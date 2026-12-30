import AmbientProjection
import TriangularHorizontal

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K) (p : Parameters K)

omit [NumberField K] in
theorem coord_first (v : InfinitePlace K) :
    firstLog w v (coordVector w p) = p.1 v - p.1 w := by
  by_cases h : v = w
  · simp [firstLog,h]
  · simp [firstLog,h,coordVector]

omit [NumberField K] in
theorem coord_lower (v : InfinitePlace K) (h : v.IsReal → (p.2.2 v).im = 0) :
    lowerMap w v (coordVector w p) = p.2.2 v := by
  apply Complex.ext
  · rfl
  · change (lowerAt w (coordVector w p) v).im = _
    by_cases q : v.IsComplex
    · simp [lowerAt,q,coordVector]
    · simp [lowerAt,q,h (by simpa using q)]

theorem coord_horizontal (v : InfinitePlace K) (h : v.IsReal → (p.2.2 v).im = 0) :
    horizontal w v (projectTangent w (selfVector p)) =
      selfVector p v - ((selfVector p v).trace / 2) • (1 : Mat) := by
  rw [project_self]
  have e : secondLog w v (coordVector w p) = p.2.1 v - p.1 w := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [horizontal,derivativeAt,velocity,coord_first,e,coord_lower w p v h,
      selfVector,trace_fin_two] <;> ring

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.coord_horizontal
