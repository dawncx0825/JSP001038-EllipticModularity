import TriangularLift

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] (w : InfinitePlace K)

theorem section_values (e : Tag K) (s : Space w) (v : InfinitePlace K) :
    len (evalArch v (sectionAt w e s)) = lengthAt w s v ∧
    off (evalArch v (sectionAt w e s)) = lowerAt w s v ∧
    height (evalArch v (sectionAt w e s)) = Real.exp (s.2.1 v) ∧
    orient v (sectionAt w e s) = e.val v := by
  obtain ⟨a,b,c,d⟩ := tri_components (length_pos w s v) (Real.exp_pos (s.2.1 v))
    (lowerAt w s v) _ (phase_norm e v)
  rw [eval_section]
  refine ⟨a,b,c,?_⟩
  by_cases h : v.IsReal
  · rw [orient_real v h,eval_section]; exact d
  · obtain ⟨g,t⟩ := e.property
    rw [← t]
    simp [phase,orient,h]

theorem tag_section (e : Tag K) (s : Space w) : tag (sectionAt w e s) = e :=
  Subtype.ext (funext fun v => (section_values w e s v).2.2.2)

theorem pos_section (e : Tag K) (s : Space w) : position w (sectionAt w e s) = s := by
  have a : size w (sectionAt w e s) = 1 := by
    rw [size,(section_values w e s w).1,lengthAt,dite_eq_left rfl]
  apply Prod.ext
  · funext v
    simp [position,(section_values w e s v.val).1,a,lengthAt,v.property]
  · apply Prod.ext
    · funext v
      simp [position,(section_values w e s v).2.2.1,a]
    · apply Prod.ext
      · funext v; simp [position,(section_values w e s v).2.1,a,lowerAt]
      · funext v; simp [position,(section_values w e s v.val).2.1,a,lowerAt,v.property]

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.tag_section
#print axioms JSP1038.Flat.Triangle.pos_section
