import SiegelScale
import SiegelLower

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

theorem finite_moves {S : Set (AF K)} (hs : IsCompact S) {B : ℝ} (hb : 0 < B)
    (C D : ℝ) :
    {g : RationalGroup K | admissible S B g ∧ g.val.det ∈ bounded S D ∧
      (line g 1 = 0 → lowerBound S C g)}.Finite := by
  obtain ⟨T,hT,t⟩ := finite_lines hs hb
  have h : {g : RationalGroup K | admissible S B g ∧ line g 1 ≠ 0}.Finite := by
    apply Set.Finite.of_injOn (f := fun g => (line g,line g⁻¹)) _ _ (hT.prod hT)
    · exact fun g e => t g e.1
    · exact fun g e d _ z => row_unique g d e.2 (congrArg Prod.fst z) (congrArg Prod.snd z)
  have k := hT.biUnion fun a _ => (bounded_finite hs D).biUnion fun d _ =>
    finite_lower hs C (a 0) d
  apply (h.union k).subset
  rintro g ⟨b,e,m⟩
  by_cases z : line g 1 = 0
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨line g,(t g b).1,
      Set.mem_iUnion₂.mpr ⟨_,e,z,rfl,rfl,m z⟩⟩)
  · exact Or.inl ⟨b,z⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.finite_moves
