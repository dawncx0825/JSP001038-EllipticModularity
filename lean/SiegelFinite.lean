import JSP1038.Proper

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

variable {P : Set (Gf K)}

def entriesOf (P : Set (Gf K)) : Set (AF K) :=
  (fun g : Gf K => g.val.det) '' P ∪
    ⋃ i : Fin 2, ⋃ j : Fin 2, (fun g : Gf K => g.val i j) '' P

theorem compact_entries (hp : IsCompact P) : IsCompact (entriesOf P) :=
  (hp.image Units.continuous_val.matrix_det).union (isCompact_iUnion fun i =>
    isCompact_iUnion fun j => hp.image (Units.continuous_val.matrix_elem i j))

theorem control_entries {g : RationalGroup K} (h : (JSP1038.diagonal g).1 ∈ P) :
    algebraMap K (AF K) g.val.det ∈ entriesOf P ∧
    ∀ i j, algebraMap K (AF K) (g.val i j) ∈ entriesOf P := by
  refine ⟨Or.inl ⟨_,h,?_⟩,fun i j =>
    Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,_,h,rfl⟩⟩)⟩
  exact ((algebraMap K (AF K)).map_det g.val).symm

theorem product_finite (hp : IsCompact P) (U : Level K) :
    ∃ S : Set (AF K), IsCompact S ∧ ∀ (x y b : G K) (g : RationalGroup K),
      x.1 ∈ P → y.1 ∈ P → b.1 ∈ U.val → JSP1038.diagonal g * x = y*b →
      algebraMap K (AF K) g.val.det ∈ S ∧ ∀ i j, algebraMap K (AF K) (g.val i j) ∈ S := by
  refine ⟨_,compact_entries ((hp.mul U.property.2).mul hp.inv),?_⟩
  intro x y b g u v a h
  apply control_entries
  rw [eq_mul_inv_of_mul_eq h]
  exact ⟨_,⟨_,v,_,a,rfl⟩,_,u,rfl⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.compact_entries
#print axioms JSP1038.Siegel.product_finite
