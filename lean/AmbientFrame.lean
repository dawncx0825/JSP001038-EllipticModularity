import TriangularTransport

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

abbrev Ambient (K : Type) [Field K] := InfinitePlace K → Mat

def raw (g : Gi K) : Ambient K := fun v => evalArch v g

omit [NumberField K] in
theorem raw_one : raw (1 : Gi K) = 1 := funext fun v => map_one (evalArch v)

omit [NumberField K] in
theorem raw_mul (x g : Gi K) : raw (x*g) = raw x * raw g :=
  funext fun v => map_mul (evalArch v) x g

def rightField (b : Ambient K) : Ambient K →L[ℝ] Ambient K :=
  (LinearMap.mulRight ℝ b).toContinuousLinearMap

theorem field_bracket (b c : Ambient K) :
    lieBracket ℝ (rightField b) (rightField c) 1 = b*c - c*b := by
  have e (z : Ambient K) : fderiv ℝ (rightField z) 1 = rightField z :=
    (rightField z).hasFDerivAt.fderiv
  unfold lieBracket
  erw [e b,e c]
  change 1*b*c - 1*c*b = _
  rw [one_mul,one_mul]

def entry (v : InfinitePlace K) (i j : Fin 2) : Ambient K →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b => b v i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [NumberField K] in
theorem raw_deriv {f : ℝ → Ambient K} {b : Ambient K} (h : ∀ v i j,
    HasDerivAt (fun t => f t v i j) (b v i j) 0) :
    HasDerivAt f b 0 := by
  apply hasDerivAt_pi.mpr
  intro v
  exact hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (h v i))

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.field_bracket
#print axioms JSP1038.Flat.Triangle.raw_deriv
