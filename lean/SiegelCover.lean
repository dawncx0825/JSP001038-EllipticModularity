import SiegelRegion
import SiegelBounds
import SiegelOpen

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open Flat.Triangle

theorem exists_strip (U : Level K) : Nonempty (Strip U) := by
  obtain ⟨P,C,k,p,h⟩ := covering_bounds U
  let Q := P * (U.val : Set (Gf K))
  let D := Q ×ˢ (⋃ t : ℝ, {y : Gi K | strict (C+1) t y})
  have o : IsOpen Q := IsOpen.mul_left U.property.1
  refine ⟨⟨Q,k.mul U.property.2,C+1,by positivity,D,
    o.prod (isOpen_iUnion fun t => strict_open _ t),?_,?_⟩⟩
  · intro x
    obtain ⟨g,y,t,e,b,r,s,l⟩ := h x
    exact ⟨g,y,⟨⟨_,b,1,U.val.one_mem,mul_one _⟩,
      Set.mem_iUnion.mpr ⟨t,widen r s l⟩⟩,e.symm⟩
  · intro x hx
    obtain ⟨t,b⟩ := Set.mem_iUnion.mp hx.2
    exact ⟨hx.1,(weak b).1,t,(weak b).2⟩

theorem exists_region (U : Level K) : Nonempty (Region U) :=
  (Classical.choice (exists_strip U)).region

end JSP1038.Siegel
#print axioms JSP1038.Siegel.exists_strip
#print axioms JSP1038.Siegel.exists_region
