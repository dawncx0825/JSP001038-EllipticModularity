import AmbientSpanning

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K) {B : Type} {n : ℕ}

theorem differential_zero (hn : 0 < n) (u : Family w n) (a : B → Ambient K)
    (ha : ∀ b, adj (a b) = a b)
    (g : Submodule.span ℝ (Set.range (projectTangent w ∘ a)) = ⊤)
    (c : B → ℝ → Gi K) (hc : ∀ b, c b 0 = 1)
    (tc : ∀ b r x, tag (x * c b r) = tag x)
    (dc : ∀ b, HasDerivAt (raw ∘ c b) (a b) 0)
    (z : ∀ (x : Gi K) (s : Fin (n+1) → B), ∑ i, (-1 : ℝ) ^ i.val • deriv (fun t =>
        readAt w n u (x * c (s i) t)
          (fun j => projectTangent w (a (i.removeNth s j)))) 0 = 0) :
    ∀ e, (domain w).d n (u e) = 0 := by
  have h (x : Gi K) : extDeriv (u (tag x)).val (position w x) = 0 := by
    have p : ContDiffAt ℝ ∞ (orbit w x) 1 := by
      rw [← raw_one]; exact orbit_smooth w x 1
    have q := ((u (tag x)).property.1 (orbit w x 1) (Set.mem_univ _)).differentiableAt
      (by simp)
    rw [← orbit_zero]
    apply chart_closed hn p q (fun b => rightField (a b))
      (fun b => (rightField _).differentiableAt)
      (fun b l => orbit_bracket w x (ha b) (ha l)) (orbit_span w x a g)
      (fun b => raw ∘ c b) (fun b => by rw [Function.comp_apply,hc,raw_one])
      (fun b => by
        have r : rightField (a b) 1 = a b := one_mul _
        rw [r]; exact dc b)
    intro s
    refine Eq.trans ?_ (z x s)
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (_ • ·)
    apply congrArg (fun f : ℝ → ℂ => deriv f 0)
    funext r
    simp only [Function.comp_apply,orbit_eval]
    change _ = (u (tag (x * c (s i) r))).val _ _
    rw [tc]
    exact congrArg ((u (tag x)).val (position w (x * c (s i) r)))
      (funext fun j => orbit_transport w x (c (s i) r) (hc (i.removeNth s j)) (dc _))
  intro e
  apply (domain w).eq_inside
  intro y hy
  have r := h (sectionAt w e y)
  rw [tag_section,pos_section] at r
  rw [Domain.d_eval _ _ hy]
  exact r

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.differential_zero
