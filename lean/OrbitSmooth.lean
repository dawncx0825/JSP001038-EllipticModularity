import OrbitNormalize

noncomputable section
namespace JSP1038.Window
open Filter Topology Real
open scoped Classical
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

open scoped ContDiff
namespace Data
variable (D : Data Γ X)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : E → X) (hc : Continuous F)
  (hs : ∀ g : Γ, ContDiff ℝ ∞ (fun y => D.height (g • F y)))

include hc hs in
theorem term_smooth (g : Γ) : ContDiff ℝ ∞ (fun y => D.term (F y) g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have h : ContDiff ℝ ∞ (fun z => D.height (F z)) := by simpa using hs 1
  by_cases k : D.selected (g • F y)
  · apply (smoothTransition.contDiff.comp (h.sub (hs g))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (D.stable (F y) g)] with z hz
    rw [term,ite_eq_left (hz.mpr k)]
    rfl
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (D.stable (F y) g)] with z hz
    rw [term,ite_eq_right (mt hz.mp k)]

include hc hs in
theorem penalty_smooth : ContDiff ℝ ∞ (fun y => D.penalty (F y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨s,h⟩ := D.term_finite (F y)
  have a : ContDiff ℝ ∞ (fun z => ∑ g ∈ s, D.term (F z) g) :=
    .sum fun g _ => D.term_smooth F hc hs g
  apply a.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually h] with z hz
  exact finsum_eq_sum_of_support_subset _ fun i hi => Classical.byContradiction fun t =>
    hi (hz i t)

include hc hs in
theorem score_smooth : ContDiff ℝ ∞ (fun y => D.score (F y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have t := D.stable (F y) 1
  simp only [one_smul] at t
  by_cases k : D.selected (F y)
  · have a := D.penalty_smooth F hc hs
    apply (smoothTransition.contDiff.comp ((contDiff_const (c := (1 : ℝ))).sub a)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually t] with z hz
    rw [score,ite_eq_left (hz.mpr k)]
    rfl
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually t] with z hz
    rw [score,ite_eq_right (mt hz.mp k)]

end Data
end JSP1038.Window
#print axioms JSP1038.Window.Data.score_smooth
