import OrbitWindow

noncomputable section
namespace JSP1038.Window
open Filter Topology Real
open scoped Classical
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

namespace Data
variable (D : Data Γ X)

theorem penalty_ge (x : X) (g : Γ) : D.term x g ≤ D.penalty x := by
  obtain ⟨s,h⟩ := D.term_finite x
  have a := h.self_of_nhds
  rw [penalty,finsum_eq_sum_of_support_subset _ (s := insert g s) (by
    intro i hi
    exact Finset.mem_insert_of_mem (Classical.byContradiction fun hn => hi (a i hn)))]
  exact Finset.single_le_sum (fun i _ => D.term_nonneg x i) (Finset.mem_insert_self _ _)

theorem kill (x : X) (u : Γ) (h : D.selected (u • x))
    (p : D.height (u • x) + 1 ≤ D.height x) : D.score x = 0 := by
  have t := D.penalty_ge x u
  rw [term,ite_eq_left h,smoothTransition.one_of_one_le (by linarith)] at t
  unfold score
  split
  · exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr t)
  · rfl

theorem score_finite (x : X) :
    ∃ s : Finset Γ, ∀ᶠ y in 𝓝 x, ∀ g ∉ s, D.score (g • y) = 0 := by
  obtain ⟨u,hu⟩ := D.reaches x
  obtain ⟨c,hc⟩ := D.bounded x u
  obtain ⟨s,hs⟩ := D.finite x (c+1)
  refine ⟨s,?_⟩
  filter_upwards [hc,hs,D.stable x u] with y hy k e
  intro g hg
  by_cases q : D.selected (g • y)
  · have r := lt_of_not_ge fun le => hg (k g q le)
    apply D.kill _ (u*g⁻¹)
    · rw [smul_smul,inv_mul_cancel_right]; exact e.mpr hu
    · rw [smul_smul,inv_mul_cancel_right]; linarith
  · rw [score,ite_eq_right q]

def total (x : X) := ∑ᶠ g : Γ, D.score (g • x)

theorem total_pos (x : X) : 0 < D.total x := by
  obtain ⟨s,h⟩ := D.score_finite x
  obtain ⟨g,e⟩ := D.attained x
  exact finsum_pos (fun _ => D.score_nonneg _) ⟨g,by rw [e]; exact zero_lt_one⟩
    (s.finite_toSet.subset fun i hi => Classical.byContradiction fun hn => hi (h.self_of_nhds i hn))

theorem total_invariant (x : X) (g : Γ) : D.total (g • x) = D.total x := by
  unfold total
  simp only [smul_smul]
  exact finsum_comp_equiv (Equiv.mulRight g) (f := fun i => D.score (i • x))

def weight (x : X) := D.score x / D.total x

theorem partition (x : X) : ∑ᶠ g : Γ, D.weight (g⁻¹ • x) = 1 := by
  simp only [weight,D.total_invariant,div_eq_mul_inv,← finsum_mul]
  rw [show ∑ᶠ g : Γ, D.score (g⁻¹ • x) = D.total x from
    finsum_comp_equiv (Equiv.inv Γ) (f := fun i => D.score (i • x))]
  exact mul_inv_cancel₀ (D.total_pos x).ne'

end Data
end JSP1038.Window
#print axioms JSP1038.Window.Data.partition
#print axioms JSP1038.Window.Data.score_finite
