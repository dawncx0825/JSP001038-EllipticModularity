import OrbitSmooth
import JSP1038.Partition

noncomputable section
namespace JSP1038.Window
open Filter Topology Real
open scoped Classical
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

open scoped ContDiff
namespace Data
variable [ContinuousConstSMul Γ X] (D : Data Γ X)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : E → X) (hc : Continuous F)
  (hs : ∀ g : Γ, ContDiff ℝ ∞ (fun y => D.height (g • F y)))

include hc hs in
theorem total_smooth : ContDiff ℝ ∞ (fun y => D.total (F y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨s,h⟩ := D.score_finite (F y)
  have a : ContDiff ℝ ∞ (fun z => ∑ g ∈ s, D.score (g • F z)) := by
    apply ContDiff.sum
    intro g _
    apply D.score_smooth (fun z => g • F z) (hc.const_smul g)
    intro j
    simp only [smul_smul]
    exact hs _
  apply a.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually h] with z hz
  exact finsum_eq_sum_of_support_subset _ fun i hi => Classical.byContradiction fun t =>
    hi (hz i t)

include hc hs in
theorem weight_smooth : ContDiff ℝ ∞ (fun y => D.weight (F y)) :=
  (D.score_smooth F hc hs).div (D.total_smooth F hc hs) (fun _ => (D.total_pos _).ne')

open Adelic Adelic.Sections.ArchComplex
variable {K : Type} [Field K] [NumberField K] {U : Level K}

def cutoff (A : Data (RationalGroup K) (Adelic.X U)) : Cutoff U where
  w x := (A.weight x : ℂ)
  locallyFinite x := by
    obtain ⟨s,h⟩ := A.score_finite x
    refine ⟨s.image Inv.inv,?_⟩
    filter_upwards [h] with y hy
    intro g hg
    have n : g⁻¹ ∉ s := fun e => hg (Finset.mem_image.mpr ⟨_,e,inv_inv _⟩)
    rw [weight,hy _ n,zero_div,Complex.ofReal_zero]
  partition x := by
    obtain ⟨s,h⟩ := A.score_finite x
    have z (g : RationalGroup K) (n : g ∉ s.image Inv.inv) : A.weight (g⁻¹ • x) = 0 := by
      rw [weight,h.self_of_nhds _ (fun e => n (Finset.mem_image.mpr ⟨_,e,inv_inv _⟩)),zero_div]
    have a := A.partition x
    rw [finsum_eq_sum_of_support_subset _ (s := s.image Inv.inv) (fun i hi =>
      Classical.byContradiction fun hn => hi (z i hn))] at a
    rw [finsum_eq_sum_of_support_subset _ (s := s.image Inv.inv) (fun i hi =>
      Classical.byContradiction fun hn => hi (by rw [z i hn,Complex.ofReal_zero])),
      ← Complex.ofReal_sum,a,Complex.ofReal_one]

end Data
end JSP1038.Window
#print axioms JSP1038.Window.Data.weight_smooth
#print axioms JSP1038.Window.Data.cutoff
