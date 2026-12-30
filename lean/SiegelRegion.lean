import SiegelHit
import DescentRegion

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open Flat.Triangle
structure Strip (U : Level K) where
  P : Set (Gf K)
  compact : IsCompact P
  C : ℝ
  pos : 0 < C
  D : Set (G K)
  op : IsOpen D
  cover : ∀ x : G K, ∃ g : RationalGroup K, g • Adelic.mk U x ∈ Adelic.mk U '' D
  bounds : ∀ x ∈ D, x.1 ∈ P ∧ shape C x.2 ∧ ∃ t, balanced C t x.2

variable {U : Level K}
theorem Strip.region (S : Strip U) : Nonempty (Region U) := by
  refine ⟨⟨Adelic.mk U '' S.D,(mk_open U).isOpenMap _ S.op,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨x,rfl⟩ := (mk_open U).surjective x
    exact S.cover x
  · let : DiscreteTopology (Gf K ⧸ U.val) := QuotientGroup.discreteTopology U.property.1
    apply (S.compact.image (QuotientGroup.continuous_mk (N := U.val))).finite_of_discrete.subset
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x.1,(S.bounds x hx).1,rfl⟩
  · have k := hit_finite U S.compact S.pos
    apply (k.union (k.image Inv.inv)).subset
    rintro g ⟨_,⟨x,hx,rfl⟩,y,hy,e⟩
    obtain ⟨a,b,t,d⟩ := S.bounds x hx
    obtain ⟨a',b',u,d'⟩ := S.bounds y hy
    rw [act_mk,mk_eq_iff] at e
    have h : aligns U g⁻¹ x y := ⟨_,e.1,e.2,(mul_inv_cancel_left _ _).symm⟩
    rcases le_total u t with z|z
    · exact Or.inr ⟨g⁻¹,⟨x,y,t,u,a,a',b,b',d,d',z,h⟩,inv_inv _⟩
    · have l := reverse h
      rw [inv_inv] at l
      exact Or.inl ⟨y,x,u,t,a',a,b',b,d',d,z,l⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.Strip.region
