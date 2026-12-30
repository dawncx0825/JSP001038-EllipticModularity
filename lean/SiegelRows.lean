import JSP1038.Proper

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K]

abbrev line (g : RationalGroup K) := fun j => g.val 0 j

theorem left_row (g : RationalGroup K) (j : Fin 2) :
    line g 0 * line g⁻¹ j + line g 1 * (g⁻¹).val 1 j = (1 : Matrix (Fin 2) (Fin 2) K) 0 j := by
  simpa only [line,Matrix.mul_apply,Fin.sum_univ_two] using!
    congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 0 j) g.val_inv

theorem row_nonzero (g : RationalGroup K) : ∃ j, line g j ≠ 0 := by
  by_contra! h
  have e := left_row g 0
  simp [h] at e

theorem inverse_nonzero (g : RationalGroup K) (h : line g 1 ≠ 0) :
    line g⁻¹ 1 ≠ 0 := by
  intro e
  have p : line g⁻¹ 0 ≠ 0 := by
    obtain ⟨j,n⟩ := row_nonzero g⁻¹
    fin_cases j
    · exact n
    · exact (n e).elim
  have k := left_row g⁻¹ 1
  simp [e,p,h] at k

theorem row_unique (g d : RationalGroup K) (h : line g 1 ≠ 0)
    (e : line g = line d) (f : line g⁻¹ = line d⁻¹) : g = d := by
  apply Units.ext
  ext i j
  fin_cases i
  · exact congrFun e j
  have k := left_row g⁻¹ j
  have l := left_row d⁻¹ j
  simp only [inv_inv] at k l
  rw [← e,← f] at l
  exact mul_left_cancel₀ (inverse_nonzero g h) (add_left_cancel (k.trans l.symm))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.row_nonzero
#print axioms JSP1038.Siegel.row_unique
