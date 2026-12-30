import AmbientBracket
import AmbientSmooth

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K)

def orbit (x : Gi K) := act w x ∘ ambientPos w

omit [NumberField K] in
theorem orbit_eval (x g : Gi K) : orbit w x (raw g) = position w (x*g) := by
  rw [orbit,Function.comp_apply,ambient_eval,act_eval]

theorem orbit_smooth (x g : Gi K) : ContDiffAt ℝ ∞ (orbit w x) (raw g) :=
  (act_smooth w x).contDiffAt.comp _ (ambient_smooth w g)

theorem orbit_bracket (x : Gi K) {a b : Ambient K} (ha : adj a = a) (hb : adj b = b) :
    fderiv ℝ (orbit w x) 1 (lieBracket ℝ (rightField a) (rightField b) 1) = 0 := by
  have h : DifferentiableAt ℝ (act w x ∘ gramCoords w) (gramMap 1) := by
    rw [← raw_one]
    exact ((act_smooth w x).contDiffAt.comp _ (coords_smooth w 1)).differentiableAt (by simp)
  change fderiv ℝ ((act w x ∘ gramCoords w) ∘ gramMap) 1 _ = _
  erw [fderiv_comp _ h (gramMap_smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,bracket_kernel ha hb,map_zero]

def projectTangent := fderiv ℝ (ambientPos w) 1

theorem orbit_transport (x g : Gi K) {c : ℝ → Gi K} {b : Ambient K}
    (hc : c 0 = 1) (h : HasDerivAt (raw ∘ c) b 0) :
    fderiv ℝ (orbit w x) (raw g) (rightField b (raw g)) =
      forward w (x*g) (projectTangent w b) := by
  let L := (LinearMap.mulLeft ℝ (raw g)).toContinuousLinearMap
  have ht : HasDerivAt (fun t => raw (g*c t)) (rightField b (raw g)) 0 := by
    simp only [raw_mul]
    exact L.hasFDerivAt.comp_hasDerivAt _ h
  have p : HasFDerivAt (orbit w x) (fderiv ℝ (orbit w x) (raw g)) (raw (g*c 0)) := by
    rw [hc,mul_one]
    exact ((orbit_smooth w x g).differentiableAt (by simp)).hasFDerivAt
  have q : HasFDerivAt (ambientPos w) (projectTangent w) ((raw ∘ c) 0) := by
    rw [Function.comp_apply,hc,projectTangent,← raw_one]
    exact ((ambient_smooth w 1).differentiableAt (by simp)).hasFDerivAt
  have r : HasFDerivAt (act w (x*g)) (forward w (x*g)) ((ambientPos w ∘ raw ∘ c) 0) := by
    rw [Function.comp_apply,Function.comp_apply,hc,ambient_eval]
    exact ((act_smooth w _).differentiable (by simp) _).hasFDerivAt
  have e := p.comp_hasDerivAt 0 ht
  have t := r.comp_hasDerivAt 0 (q.comp_hasDerivAt 0 h)
  simp only [Function.comp_def,orbit_eval,ambient_eval,act_eval,mul_assoc] at e t
  exact e.unique t

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.orbit_bracket
#print axioms JSP1038.Flat.Triangle.orbit_transport
