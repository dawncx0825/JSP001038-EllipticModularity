import JSP1038.Proper

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def bounded (S : Set (AF K)) (B : ℝ) : Set K :=
  {x | algebraMap K (AF K) x ∈ S ∧ ∀ w : InfinitePlace K, ‖w.embedding x‖ ≤ B}

theorem bounded_finite {S : Set (AF K)} (h : IsCompact S) (B : ℝ) :
    (bounded S B).Finite := by
  have c : IsCompact {a : InfinitePlace K → ℂ | ∀ w, a w ∈ Metric.closedBall 0 B} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply (finite_rational (h.prod c)).subset
  intro x hx
  exact ⟨hx.1,fun w => by simpa only [Metric.mem_closedBall,dist_zero_right,rational] using hx.2 w⟩

theorem uniform_lower {S : Set (AF K)} (h : IsCompact S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : ℝ, ∀ x ∈ bounded S b, x ≠ 0 → ε ≤ b := by
  let w : InfinitePlace K := Classical.arbitrary _
  let A := ((bounded_finite h 1).sdiff (t := {0})).toFinset
  have m (x : K) : x ∈ A ↔ x ∈ bounded S 1 ∧ x ≠ 0 := by simp [A]
  let F := insert 1 (A.image fun x => ‖w.embedding x‖)
  obtain ⟨ε,hε,lo⟩ := Finset.exists_min_image F id ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨ε,?_,?_⟩
  · rcases Finset.mem_insert.mp hε with e | e
    · rw [e]; exact one_pos
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp e
    exact norm_pos_iff.mpr ((map_ne_zero w.embedding).mpr ((m x).mp hx).2)
  · intro b x hx ne
    rcases le_total 1 b with e|e
    · exact (lo 1 (Finset.mem_insert_self _ _)).trans e
    have hx' := (m x).mpr ⟨⟨hx.1,fun v => (hx.2 v).trans e⟩,ne⟩
    exact (lo _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx'))).trans (hx.2 w)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.bounded_finite
#print axioms JSP1038.Siegel.uniform_lower
