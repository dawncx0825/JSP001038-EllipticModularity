import TriangularCutoff

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

structure Region (U : Level K) where
  O : Set (X U)
  op : IsOpen O
  reaches : ∀ x : X U, ∃ g : RationalGroup K, g • x ∈ O
  parts : (finitePart U '' O).Finite
  overlap : {g : RationalGroup K | ∃ x ∈ O, g⁻¹ • x ∈ O}.Finite

namespace Region
variable (C : Region U)

theorem locally_finite (x : X U) :
    ∃ S : Finset (RationalGroup K), ∀ᶠ y in 𝓝 x, ∀ g : RationalGroup K,
      g⁻¹ • y ∈ C.O → g ∈ S := by
  obtain ⟨a,ha⟩ := C.reaches x
  refine ⟨C.overlap.toFinset.image (fun g => a⁻¹ * g),?_⟩
  filter_upwards [(continuous_const_smul a).continuousAt.eventually (C.op.eventually_mem ha)]
    with y hy
  intro g hg
  refine Finset.mem_image.mpr ⟨a*g,C.overlap.mem_toFinset.mpr ⟨a • y,hy,?_⟩,inv_mul_cancel_left _ _⟩
  rwa [mul_inv_rev,smul_smul,inv_mul_cancel_right]

theorem representatives :
    ∃ A : Finset (Gf K), ∀ x : G K, Adelic.mk U x ∈ C.O → ∃ y ∈ A, y⁻¹ * x.1 ∈ U.val := by
  refine ⟨C.parts.toFinset.image Quotient.out,fun x hx => ?_⟩
  let b : Gf K ⧸ U.val := x.1
  exact ⟨b.out,Finset.mem_image.mpr ⟨b,C.parts.mem_toFinset.mpr ⟨_,hx,rfl⟩,rfl⟩,
    QuotientGroup.eq.mp (Quotient.out_eq b)⟩

end Region

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.Region.locally_finite
#print axioms JSP1038.Flat.Triangle.Region.representatives
