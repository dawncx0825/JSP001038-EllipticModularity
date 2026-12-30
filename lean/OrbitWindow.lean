import Mathlib

/-! Smooth orbit cutoff by comparison with lower heights.
Only a locally finite set of competitors is needed at each point. -/
noncomputable section
namespace JSP1038.Window
open Filter Topology Real
open scoped Classical
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

structure Data (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] where
  selected : X → Prop
  height : X → ℝ
  reaches : ∀ x, ∃ g : Γ, selected (g • x)
  bounded : ∀ x (g : Γ), ∃ c : ℝ, ∀ᶠ y in 𝓝 x, height (g • y) < c
  stable : ∀ x (g : Γ), ∀ᶠ y in 𝓝 x, selected (g • y) ↔ selected (g • x)
  finite : ∀ x c, ∃ s : Finset Γ, ∀ᶠ y in 𝓝 x, ∀ g : Γ, selected (g • y) →
    height (g • y) ≤ c → g ∈ s

namespace Data
variable (D : Data Γ X)

def term (x : X) (g : Γ) : ℝ :=
  if D.selected (g • x) then smoothTransition (D.height x - D.height (g • x)) else 0

def penalty (x : X) := ∑ᶠ g : Γ, D.term x g

def score (x : X) : ℝ :=
  if D.selected x then smoothTransition (1 - D.penalty x) else 0

theorem term_nonneg (x : X) (g : Γ) : 0 ≤ D.term x g := by
  unfold term; split
  · exact smoothTransition.nonneg _
  · exact le_rfl

theorem score_nonneg (x : X) : 0 ≤ D.score x := by
  unfold score; split
  · exact smoothTransition.nonneg _
  · exact le_rfl

theorem term_finite (x : X) :
    ∃ s : Finset Γ, ∀ᶠ y in 𝓝 x, ∀ g ∉ s, D.term y g = 0 := by
  obtain ⟨c,hc⟩ := D.bounded x 1
  obtain ⟨s,hs⟩ := D.finite x c
  refine ⟨s,?_⟩
  filter_upwards [hc,hs] with y hy k
  rw [one_smul] at hy
  intro g hg
  unfold term
  split
  · next e =>
      apply smoothTransition.zero_of_nonpos
      exact sub_nonpos.mpr (hy.le.trans (le_of_not_ge fun t => hg (k g e t)))
  · rfl

theorem min_exists (x : X) :
    ∃ g : Γ, D.selected (g • x) ∧ ∀ k : Γ, D.selected (k • x) →
      D.height (g • x) ≤ D.height (k • x) := by
  obtain ⟨u,hu⟩ := D.reaches x
  obtain ⟨s,hs⟩ := D.finite x (D.height (u • x))
  have r := hs.self_of_nhds
  let t := s.filter (fun g => D.selected (g • x))
  have m : u ∈ t := Finset.mem_filter.mpr ⟨r u hu le_rfl,hu⟩
  obtain ⟨g,hg,lo⟩ := Finset.exists_min_image t (fun g => D.height (g • x)) ⟨u,m⟩
  refine ⟨g,(Finset.mem_filter.mp hg).2,fun k hk => ?_⟩
  rcases le_total (D.height (u • x)) (D.height (k • x)) with h|h
  · exact (lo u m).trans h
  · exact lo k (Finset.mem_filter.mpr ⟨r k hk h,hk⟩)

theorem attained (x : X) : ∃ g : Γ, D.score (g • x) = 1 := by
  obtain ⟨g,hg,lo⟩ := D.min_exists x
  have z : D.penalty (g • x) = 0 := by
    unfold penalty
    apply finsum_eq_zero_of_forall_eq_zero
    intro k
    rw [term,smul_smul]
    split
    · next h => exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr (lo _ h))
    · rfl
  exact ⟨g,by rw [score,ite_eq_left hg,z,sub_zero,smoothTransition.one]⟩

end Data
end JSP1038.Window
#print axioms JSP1038.Window.Data.term_finite
#print axioms JSP1038.Window.Data.attained
