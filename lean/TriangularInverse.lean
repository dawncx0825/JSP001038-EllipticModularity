import TriangularFamily

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NumberField K] in
theorem RegularFamily.inv {f : E → Gi K} (h : RegularFamily f) :
    RegularFamily (fun s => (f s)⁻¹) := by
  intro v i j
  have e (s : E) : evalArch v (f s)⁻¹ = (evalArch v (f s))⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← map_mul,mul_inv_cancel,map_one]
  simp only [e,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply ((h.det v).inv (fun s => eval_det v (f s))).mul
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  · exact h v 1 1
  · exact (h v 0 1).neg
  · exact (h v 1 0).neg
  · exact h v 0 0

theorem section_family (e : Tag K) {f : E → Space w} (h : ContDiff ℝ ∞ f) :
    RegularFamily (fun s => sectionAt w e (f s)) := by
  intro v i j
  simp only [eval_section]
  exact (entry_smooth w e v i j).comp h

theorem inverse_smooth (e : Tag K) :
    ContDiff ℝ ∞ (fun s => inverse w (sectionAt w e s)) := by
  have a : ContDiff ℝ ∞ (Function.uncurry (fun s => act w (sectionAt w e s)⁻¹)) :=
    position_family w ((section_family w e contDiff_fst).inv.mul
      (section_family w (tag 1) contDiff_snd))
  simp only [inverse,pos_section,push]
  exact a.fderiv contDiff_id (by simp)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.RegularFamily.inv
#print axioms JSP1038.Flat.Triangle.inverse_smooth
