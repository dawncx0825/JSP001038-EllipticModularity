import CuspParabolic
import TriangularTransport
import SiegelArch

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
variable (w : InfinitePlace K)

def retract (r : ℝ) (s : Space w) : Space w :=
  (s.1, fun v => s.2.1 v - r, s.2.2)

omit [NumberField K] in
theorem retract_zero (s : Space w) : retract w 0 s = s := by
  simp [retract]

theorem retract_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × Space w => retract w p.1 p.2) := by
  unfold retract
  refine .prodMk (by fun_prop) (.prodMk (contDiff_pi.mpr fun v => ?_) (by fun_prop))
  fun_prop

omit [NumberField K] in
theorem shift_triangle {A : Mat} (a : A 0 1 = 0) (l h r : ℝ) (z e : ℂ) :
    let B := A * tri l z (Real.exp h) e
    let C := A * tri l z (Real.exp (h-r)) e
    len C = len B ∧ off C = off B ∧ height C = height B / Real.exp r := by
  dsimp only
  have b : len (A * tri l z (Real.exp (h-r)) e) = len (A * tri l z (Real.exp h) e) := by
    simp [len,Gram.diag,Matrix.mul_apply,Fin.sum_univ_two,tri,a]
  refine ⟨b,?_,?_⟩
  · rw [off,off,b]
    simp [form,Matrix.mul_apply,Fin.sum_univ_two,tri,a]
  · rw [height,height,b,det_mul,det_mul,tri_det,tri_det,Real.exp_sub,Complex.ofReal_div]
    simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    ring

omit [NumberField K] in
theorem shift_action (g : Gi K) (h : ∀ v, evalArch v g 0 1 = 0) (r : ℝ) (s : Space w) :
    Triangle.act w g (retract w r s) = retract w r (Triangle.act w g s) := by
  let x := g * sectionAt w (tag 1) s
  let y := g * sectionAt w (tag 1) (retract w r s)
  have m (v : InfinitePlace K) : len (evalArch v y) = len (evalArch v x) ∧
      off (evalArch v y) = off (evalArch v x) ∧
      height (evalArch v y) = height (evalArch v x) / Real.exp r := by
    simp only [x,y,map_mul,eval_section]
    exact shift_triangle (h v) (lengthAt w s v) (s.2.1 v) r (lowerAt w s v) _
  have j : size w y = size w x := (m w).1
  change position w y = retract w r (position w x)
  simp only [position,retract,j,fun v => (m v).1,fun v => (m v).2.1,fun v => (m v).2.2]
  congr 2
  funext v
  rw [div_right_comm, Real.log_div (div_ne_zero (height_pos (eval_det _ _)).ne'
    (size_pos w x).ne') (Real.exp_pos _).ne',Real.log_exp]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.shift_triangle
#print axioms JSP1038.Siegel.shift_action
