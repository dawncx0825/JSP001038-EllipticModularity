import AmbientClosed

noncomputable section
namespace JSP1038.Flat.Triangle
open VectorField
open scoped ContDiff Classical
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K]
variable (w : InfinitePlace K) {B : Type} {n : ℕ} (u : Family w n)
variable (a : B → Ambient K) (c : B → ℝ → Gi K)
    (hc : ∀ b, c b 0 = 1) (tc : ∀ b r x, tag (x * c b r) = tag x)
    (dc : ∀ b, HasDerivAt (raw ∘ c b) (a b) 0)

def values (s : Fin n → B) (x : Gi K) :=
  readAt w n u x (fun i => projectTangent w (a (s i)))

def observe (x : Gi K) (s : Fin n → B) (r : Ambient K) :=
  (u (tag x)).val (orbit w x r) (fun j =>
    fderiv ℝ (orbit w x) r (rightField (a (s j)) r))

include hc tc dc in
theorem values_jet (x : Gi K) (s : Fin n → B) (b : B) :
    HasDerivAt (fun r => values w u a s (x * c b r))
      (fderiv ℝ (observe w u a x s) 1 (rightField (a b) 1)) 0 := by
  have p : ContDiffAt ℝ ∞ (orbit w x) 1 := by
    rw [← raw_one]; exact orbit_smooth w x 1
  have q := ((u (tag x)).property.1 (orbit w x 1) (Set.mem_univ _)).differentiableAt
    (by simp)
  have d : DifferentiableAt ℝ (observe w u a x s) 1 :=
    (q.comp 1 (p.differentiableAt (by simp))).continuousAlternatingMap_apply
      (g := fun j r => fderiv ℝ (orbit w x) r (rightField (a (s j)) r)) (fun j =>
        ((p.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
          ((rightField _).differentiableAt))
  have k : HasFDerivAt (observe w u a x s) (fderiv ℝ (observe w u a x s) 1)
      ((raw ∘ c b) 0) := by rw [Function.comp_apply,hc,raw_one]; exact d.hasFDerivAt
  have e : observe w u a x s ∘ (raw ∘ c b) =
      (fun r => values w u a s (x * c b r)) := by
    funext r
    simp only [Function.comp_apply,observe,orbit_eval]
    change _ = (u (tag (x * c b r))).val _ _
    rw [tc]
    exact congrArg ((u (tag x)).val (position w (x * c b r)))
      (funext fun j => orbit_transport w x (c b r) (hc (s j)) (dc _))
  rw [← e,show rightField (a b) 1 = _ from one_mul (a b)]
  exact k.comp_hasDerivAt 0 (dc b)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.values_jet
