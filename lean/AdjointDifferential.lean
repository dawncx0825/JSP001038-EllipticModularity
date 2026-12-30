import AdjointChart
import AdjointOrbit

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

include hc tc dc in
theorem values_d (ha : ∀ b, adj (a b) = a b) (x : Gi K) (s : Fin (n+1) → B) :
    values w (fun e => (domain w).d n (u e)) a s x =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val •
        deriv (fun r => values w u a (i.removeNth s) (x * c (s i) r)) 0 := by
  have p : ContDiffAt ℝ ∞ (orbit w x) 1 := by
    rw [← raw_one]; exact orbit_smooth w x 1
  have q := ((u (tag x)).property.1 (orbit w x 1) (Set.mem_univ _)).differentiableAt
    (by simp)
  have k := chart_all p q (fun b => rightField (a b))
    (fun b => (rightField _).differentiableAt)
    (fun b l => orbit_bracket w x (ha b) (ha l)) s
  change ((domain w).d n (u (tag x))).val (position w x)
    (fun i => forward w x (projectTangent w (a (s i)))) = _
  rw [Domain.d_eval _ _ (show position w x ∈ (domain w).U from Set.mem_univ _)]
  have e : (fun i => forward w x (projectTangent w (a (s i)))) =
      (fun i => fderiv ℝ (orbit w x) 1 (rightField (a (s i)) 1)) :=
    funext fun i => (orbit_at_one w x _).symm
  rw [e,← orbit_zero]
  refine k.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(values_jet w u a c hc tc dc x (i.removeNth s) (s i)).deriv]
  rfl

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.values_d
