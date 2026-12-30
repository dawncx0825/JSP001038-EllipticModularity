import DescentBetti
import DescentSum

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

theorem of_region (C : Region U) : FiniteWindow w U := by
  obtain ⟨f,h,s,k⟩ := slice_bump w C.O C.op
  let a (x : X U) := ((f x / total f x : ℝ) : ℂ)
  have outside (x : X U) : ∃ S : Finset (RationalGroup K), ∀ᶠ y in 𝓝 x,
      ∀ g ∉ S, a (g⁻¹ • y) = 0 := by
    obtain ⟨S,m⟩ := C.outside s x
    refine ⟨S,?_⟩
    filter_upwards [m] with y hy g hg
    simp only [a,hy g hg,zero_div,Complex.ofReal_zero]
  have part (x : X U) : ∑ᶠ g : RationalGroup K, a (g⁻¹ • x) = 1 := by
    obtain ⟨S,m⟩ := C.outside s x
    have d : total f x = ∑ g ∈ S, f (g⁻¹ • x) :=
      finsum_eq_sum_of_support_subset _ (fun i hi => Classical.byContradiction fun hn =>
        hi (m.self_of_nhds i hn))
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun i hi =>
      Classical.byContradiction fun hn => hi (by simp only [a,m.self_of_nhds i hn,zero_div,Complex.ofReal_zero]))]
    simp only [a,total_left,← Complex.ofReal_sum,← Finset.sum_div,← d,
      div_self (C.positive s k x).ne',Complex.ofReal_one]
  let V : Cutoff U := ⟨a,outside,part⟩
  refine ⟨V,fun y e => Complex.ofRealCLM.contDiff.comp
    ((h y e).div (C.smooth_total w s h y e) (fun _ => (C.positive s k _).ne')),?_⟩
  have m (x : X U) (b : V.w x ≠ 0) : x ∈ C.O := by
    rw [← s]
    intro z
    apply b
    change a x = 0
    simp only [a,z,zero_div,Complex.ofReal_zero]
  obtain ⟨A,ha⟩ := C.representatives
  exact ⟨A,C.overlap.toFinset,fun x hx =>
    ⟨ha x (m _ hx),fun g hg => C.overlap.mem_toFinset.mpr ⟨_,m _ hx,m _ hg⟩⟩⟩

include w in
theorem finite_of_region (B : Good U) (C : Region U) (n : ℕ) :
    FiniteDimensional ℚ (Period.H U n) :=
  betti_finite w B (of_region w C) n

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.of_region
#print axioms JSP1038.Flat.Triangle.finite_of_region
