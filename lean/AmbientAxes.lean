import AmbientPaths
import AmbientParameters

noncomputable section
namespace JSP1038.Direct
open Matrix NumberField InfinitePlace.Completion Realization.Model Adelic Tangent
open Flat.Triangle
open scoped Classical ComplexConjugate Matrix.Norms.Elementwise
set_option maxHeartbeats 2900000
variable {K : Type} [Field K] [NumberField K]

abbrev AxisLabel := Option (Fin 3)

def axisPath : AxisLabel → ℝ → Mat
  | none => fun t => (Real.exp t : ℂ) • (1 : Mat)
  | some j => fun t => (ComplexVector.path j t).val

def speed : AxisLabel → Mat
  | none => 1
  | some j => ComplexVector.axis j

def params (v : InfinitePlace K) : AxisLabel → Parameters K
  | none => spike v 1 1 0
  | some j => ![spike v 1 (-1) 0,spike v 0 0 2,spike v 0 0 (-2*Complex.I)] j

theorem axis_initial (k : AxisLabel) : axisPath k 0 = 1 := by
  cases k <;> simp [axisPath,ComplexVector.path_zero]

theorem axis_positive (k : AxisLabel) (t : ℝ) :
    (axisPath k t).det = (‖(axisPath k t).det‖ : ℂ) := by
  cases k with
  | none =>
    simp [axisPath,norm_pow,-Complex.ofReal_exp]
  | some j => simp [axisPath,ComplexVector.path_det]

theorem axis_jet (k : AxisLabel) (i j : Fin 2) :
    HasDerivAt (fun t => axisPath k t i j) (speed k i j) 0 := by
  cases k with
  | none =>
    simpa only [one_mul] using! jet_exp.mul_const ((1 : Mat) i j)
  | some k =>
    fin_cases k
    · change HasDerivAt (fun t => (ComplexVector.path 0 t).val i j) (ComplexVector.axis 0 i j) 0
      simp only [fun t => (ComplexVector.which t).1]
      exact jet_split i j
    · change HasDerivAt (fun t => (ComplexVector.path 1 t).val i j) (ComplexVector.axis 1 i j) 0
      simp only [fun t => (ComplexVector.which t).2.1]
      exact jet_hyper 1 1 i j
    · change HasDerivAt (fun t => (ComplexVector.path 2 t).val i j) (ComplexVector.axis 2 i j) 0
      simp only [fun t => (ComplexVector.which t).2.2]
      exact jet_hyper Complex.I (-Complex.I) i j

omit [NumberField K] in
theorem axis_speed (v u : InfinitePlace K) (k : AxisLabel) :
    selfVector (params v k) u = if u = v then speed k else 0 := by
  by_cases h : u = v
  · subst u
    rcases k with _|k
    · ext i j; fin_cases i <;> fin_cases j <;> simp [params,spike,selfVector,speed]
    · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [params,spike,selfVector,speed,ComplexVector.axis,splitH,cross]
      ring
  · rcases k with _|k
    · ext i j; fin_cases i <;> fin_cases j <;> simp [params,spike,selfVector,h]
    · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [params,spike,selfVector,h]

end JSP1038.Direct
#print axioms JSP1038.Direct.axis_jet
#print axioms JSP1038.Direct.axis_speed
