import TriangularAdjoint

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

def derivativeAt (v : InfinitePlace K) : Space w →ₗ[ℝ] Mat where
  toFun := velocity w v
  map_add' s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [velocity] <;> ring
  map_smul' c s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [velocity,Complex.real_smul] <;> ring

def horizontal (v : InfinitePlace K) : Space w →ₗ[ℝ] Mat :=
  (2 : ℂ)⁻¹ • derivativeAt w v

omit [NumberField K] in
theorem horizontal_trace (v : InfinitePlace K) (s : Space w) :
    (horizontal w v s).trace = 0 := by
  rw [horizontal,LinearMap.smul_apply,trace_smul]
  simp [derivativeAt,velocity,trace_fin_two]

omit [NumberField K] in
theorem horizontal_symm (v : InfinitePlace K) (h : v.IsReal) (s : Space w) :
    (horizontal w v s)ᵀ = horizontal w v s := by
  rw [horizontal,LinearMap.smul_apply,transpose_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [derivativeAt,velocity,lowerMap,lower_real _ _ _ h]

theorem horizontal_transport (g : Gi K) (hg : atInfinity g) (v : InfinitePlace K) (s : Space w) :
    horizontal w v (forward w g s) * evalArch v g = evalArch v g * horizontal w v s := by
  rw [horizontal,LinearMap.smul_apply,LinearMap.smul_apply,Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg ((2 : ℂ)⁻¹ • ·) (velocity_act w g hg v s)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.horizontal_trace
#print axioms JSP1038.Flat.Triangle.horizontal_symm
#print axioms JSP1038.Flat.Triangle.horizontal_transport
