import DescentBump
import DescentRegion

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

variable {f : X U → ℝ}

theorem smooth_shift (h : smoothOnSlices w U f) (g : RationalGroup K) :
    smoothOnSlices w U (fun x => f (g • x)) := by
  intro y e
  let a := (JSP1038.diagonal g).2
  have k := (h ((JSP1038.diagonal g).1 * y) (perm g⁻¹ e)).comp
    (position_smooth w a e)
  convert k using 1
  funext z
  have b : tag (a * sectionAt w e z) = perm g⁻¹ e := by
    simpa only [inv_inv,tag_section] using perm_eval g⁻¹ (sectionAt w e z)
  simp only [Function.comp_apply,← b,section_eq,act_mk]
  rfl

def total (f : X U → ℝ) (x : X U) := ∑ᶠ g : RationalGroup K, f (g⁻¹ • x)

theorem total_left (f : X U → ℝ) (x : X U) (a : RationalGroup K) :
    total f (a • x) = total f x := by
  rw [total,total,← finsum_comp_equiv (Equiv.mulLeft a)]
  simp only [Equiv.coe_mulLeft,mul_inv_rev,smul_smul,inv_mul_cancel_right]

namespace Region
variable (C : Region U) (s : Function.support f = C.O)

include s in
theorem outside (x : X U) :
    ∃ S : Finset (RationalGroup K), ∀ᶠ y in 𝓝 x, ∀ g ∉ S, f (g⁻¹ • y) = 0 := by
  obtain ⟨S,h⟩ := C.locally_finite x
  refine ⟨S,?_⟩
  filter_upwards [h] with y hy
  exact fun g hg => Classical.byContradiction fun hn =>
    hg (hy g (by rw [← s]; exact hn))

include s in
theorem positive (h : ∀ x, 0 ≤ f x) (x : X U) : 0 < total f x := by
  obtain ⟨S,k⟩ := C.outside s x
  obtain ⟨g,hg⟩ := C.reaches x
  rw [← s] at hg
  refine finsum_pos (fun _ => h _) ⟨g⁻¹,?_⟩
    (S.finite_toSet.subset fun i hi => Classical.byContradiction fun hn => hi (k.self_of_nhds i hn))
  rw [inv_inv]
  exact lt_of_le_of_ne (h _) (Ne.symm hg)

include s in
theorem smooth_total (h : smoothOnSlices w U f) : smoothOnSlices w U (total f) := by
  intro y e
  let F (z : Space w) := Adelic.mk U (y,sectionAt w e z)
  have c : Continuous F := continuous_quot_mk.comp (continuous_const.prodMk (section_cont w e))
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨S,k⟩ := C.outside s (F z)
  have b : ContDiff ℝ ∞ (fun u => ∑ g ∈ S, f (g⁻¹ • F u)) :=
    .sum fun g _ => smooth_shift w h g⁻¹ y e
  apply b.contDiffAt.congr_of_eventuallyEq
  filter_upwards [c.continuousAt.eventually k] with u hu
  exact finsum_eq_sum_of_support_subset _ fun i hi => Classical.byContradiction fun hn =>
    hi (hu i hn)

end Region

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.total_left
#print axioms JSP1038.Flat.Triangle.Region.positive
#print axioms JSP1038.Flat.Triangle.Region.smooth_total
