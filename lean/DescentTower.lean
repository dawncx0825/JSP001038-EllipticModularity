import DescentRegion

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

variable {L : Level K}
namespace Region

theorem lift_region (C : Region U) (h : L.val ≤ U.val) : Nonempty (Region L) := by
  let r : X L → X U := Adelic.shift 1 (fits_one h)
  have rm (x : G K) : r (Adelic.mk L x) = Adelic.mk U x := by
    change Adelic.mk U (x * 1) = _
    rw [mul_one]
  have e (g : RationalGroup K) (x : X L) : r (g • x) = g • r x := by
    induction x using Quot.inductionOn with
    | h x => change r (g • Adelic.mk L x) = g • r (Adelic.mk L x); rw [act_mk,rm,rm,act_mk]
  have co : Continuous r := (Adelic.shift 1 (fits_one h)).hom.continuous
  refine ⟨⟨r ⁻¹' C.O,C.op.preimage co,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨g,hg⟩ := C.reaches (r x)
    exact ⟨g,by rwa [Set.mem_preimage,e]⟩
  · obtain ⟨A,a⟩ := C.representatives
    let D := ⋃ y ∈ A, (fun z : Gf K => y*z) '' (U.val : Set (Gf K))
    have hc : IsCompact D := A.isCompact_biUnion fun y _ =>
      U.property.2.image (continuous_const.mul continuous_id)
    let : DiscreteTopology (Gf K ⧸ L.val) := QuotientGroup.discreteTopology L.property.1
    apply (hc.image (QuotientGroup.continuous_mk (N := L.val))).finite_of_discrete.subset
    rintro _ ⟨x,hx,rfl⟩
    induction x using Quot.inductionOn with
    | h x =>
      change r (Adelic.mk L x) ∈ C.O at hx
      rw [rm] at hx
      obtain ⟨y,hy,k⟩ := a x hx
      exact ⟨x.1,Set.mem_iUnion₂.mpr ⟨y,hy,_,k,mul_inv_cancel_left _ _⟩,rfl⟩
  · apply C.overlap.subset
    rintro g ⟨x,hx,k⟩
    exact ⟨r x,hx,by change r (g⁻¹ • x) ∈ C.O at k; rwa [e] at k⟩

end Region

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.Region.lift_region
