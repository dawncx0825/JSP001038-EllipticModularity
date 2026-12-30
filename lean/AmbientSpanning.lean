import AmbientOrbit
import ExteriorTest
import TriangularReading

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K) {B : Type}

omit [NumberField K] in
theorem orbit_zero (x : Gi K) : orbit w x 1 = position w x := by
  rw [← raw_one,orbit_eval,mul_one]

theorem orbit_at_one (x : Gi K) (b : Ambient K) :
    fderiv ℝ (orbit w x) 1 (rightField b 1) = forward w x (projectTangent w b) := by
  have e : DifferentiableAt ℝ (ambientPos w) 1 := by
    rw [← raw_one]; exact (ambient_smooth w 1).differentiableAt (by simp)
  have z : ambientPos w 1 = position w 1 := by rw [← raw_one,ambient_eval]
  have r : rightField b 1 = b := one_mul b
  unfold orbit
  erw [fderiv_comp _ ((act_smooth w x).differentiable (by simp) _) e,
    ContinuousLinearMap.comp_apply,r,z]
  rfl

theorem orbit_span (x : Gi K) (a : B → Ambient K)
    (h : Submodule.span ℝ (Set.range (projectTangent w ∘ a)) = ⊤) :
    Submodule.span ℝ (Set.range fun b => fderiv ℝ (orbit w x) 1 (rightField (a b) 1)) = ⊤ := by
  simp only [orbit_at_one]
  have q : Function.Surjective (forward w x) := by
    intro y
    exact ⟨inverse w x y,DFunLike.congr_fun (forward_inverse w x) y⟩
  have e := congrArg (Submodule.map (forward w x).toLinearMap) h
  rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr q,← Set.range_comp] at e
  exact e

theorem positive_dimension (v : InfinitePlace K) : 0 < bottomDegree K := by
  unfold bottomDegree InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces
  by_cases h : v.IsReal
  · exact Nat.add_pos_left (Fintype.card_pos_iff.mpr ⟨⟨v,h⟩⟩) _
  · exact Nat.add_pos_right _ (Fintype.card_pos_iff.mpr ⟨⟨v,by simpa using h⟩⟩)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.orbit_span
