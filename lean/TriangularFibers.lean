import TriangularAction
import TriangularSmooth

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

theorem section_cont (e : Tag K) : Continuous (sectionAt w e) := by
  apply continuous_pi
  intro v
  apply continuous_lift v (fun s => matrix w e s v) (real_matrix w e v) (fun s => matrix_det w e s v)
  apply continuous_matrix
  exact fun i j => (entry_smooth w e v i j).continuous

omit [NumberField K] in
theorem section_rep (x : Gi K) :
    atInfinity (x⁻¹ * sectionAt w (tag x) (position w x)) := by
  have h : sectionAt w (tag x) (position w x) = path w (1,x) := by
    funext v
    have a : evalArch v (sectionAt w (tag x) (position w x)) = evalArch v (path w (1,x)) := by
      rw [eval_section,matrix_eval,path_eval,at_one]
      rfl
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v).injective
      (congrArg (fun M => M i j) a)
  rw [h]
  exact endpoint w x

omit [NumberField K] in
theorem same_pos (x b : Gi K) (h : atInfinity b) :
    tag (x*b) = tag x ∧ position w (x*b) = position w x := by
  obtain ⟨r,hr,u⟩ := h
  exact ⟨Subtype.ext (funext fun v => orient_mul v x b hr (u v).1 (u v).2),
    position_mul w x b r hr (fun v => (u v).1)⟩

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.section_cont
#print axioms JSP1038.Flat.Triangle.section_rep
#print axioms JSP1038.Flat.Triangle.same_pos
