import HeightClipped
import HeightRotation
import HeightScaling

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)



local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)


theorem normalized_sections {A : Set (Space w)} (h : IsCompact A) :
    ∃ P : Set (Gi K), IsCompact P ∧ ∀ (s : Space w) (r : ℝ), 0 ≤ r →
      retract w r s ∈ A → ∀ e : Tag K, ∃ z ∈ P, sectionAt w e s = raiseBy K r * z := by
  let f := fun t : ℝ × Space w => dilateOff w t.1 t.2
  have c : Continuous f := by unfold f dilateOff; fun_prop
  have k := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod h).image c
  let := tags_finite (K := K)
  refine ⟨_,isCompact_iUnion (fun e => k.image (section_cont w e)),fun s r p q e => ?_⟩
  refine ⟨sectionAt w e (dilateOff w (Real.exp (-r)) (retract w r s)),?_,?_⟩
  · exact Set.mem_iUnion.mpr ⟨e,_,⟨(Real.exp (-r),retract w r s),
      ⟨⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr p)⟩,q⟩,rfl⟩,rfl⟩
  · rw [raise_section,raisePos_cancel]

theorem normalize_strip {C : ℝ} (c : 0 < C) (w : InfinitePlace K) :
    ∃ P : Set (Gi K), IsCompact P ∧ ∀ x : Gi K, shape C x →
      ∀ t : ℝ, 1 ≤ t → balanced C t x → ∃ z ∈ P, x = raiseBy K (Real.log t) * z := by
  obtain ⟨A,k,h⟩ := position_box w c
  obtain ⟨P,p,q⟩ := normalized_sections w k
  obtain ⟨J,j,d⟩ := compact_adjust w c
  refine ⟨P*J,p.mul j,fun x s t l b => ?_⟩
  obtain ⟨z,m,e⟩ := q _ _ (Real.log_nonneg l) (h x s t l b) (tag x)
  refine ⟨_,⟨z,m,_,d x s,rfl⟩,?_⟩
  rw [← mul_assoc,← e,adjust,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left]

variable (S : EndData U) (y : Gf K)

theorem normalize_clip :
    ∃ P : Set (Gi K), IsCompact P ∧ ∀ n x t, inside S y x t →
      ∃ z ∈ P, sectionAt w (tag x) (clipAt w S n y (tag x) (position w x)) =
        raiseBy K (depth S y n x t) * z := by
  obtain ⟨A,k,h⟩ := clip_box w S y
  obtain ⟨P,p,q⟩ := normalized_sections w k
  exact ⟨P,p,fun n x t d => q _ _ (le_max_left _ _) (h n x t d) (tag x)⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.normalized_sections
#print axioms JSP1038.Siegel.normalize_strip
#print axioms JSP1038.Siegel.normalize_clip
