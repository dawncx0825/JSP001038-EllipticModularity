import HyperbolicFlow
import ComplexDirections

/-! Three Hermitian directions of equal length, in the actual complex Lie action. -/
noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent
set_option maxHeartbeats 5300000

def axis (i : Fin 3) : Mat := ![splitH ℂ,cross 1 1,cross Complex.I (-Complex.I)] i

def path (i : Fin 3) (t : ℝ) : GL (Fin 2) ℂ :=
  (Matrix.isUnit_exp ((t : ℂ) • axis i)).unit

theorem which (t : ℝ) :
    (path 0 t).val = splitExp ℂ t ∧
    (path 1 t).val = hyper 1 1 t ∧
    (path 2 t).val = hyper Complex.I (-Complex.I) t :=
  ⟨exp_split complex_law t,exp_cross complex_law (one_mul 1) t,
    exp_cross complex_law (show Complex.I * -Complex.I = 1 by simp) t⟩

theorem path_det (i : Fin 3) (t : ℝ) : (path i t).val.det = 1 := by
  obtain ⟨a,b,c⟩ := which t
  fin_cases i
  · change (path 0 t).val.det = _
    rw [a,splitExp,det_diagonal,Fin.prod_univ_two]
    change (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = _
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  · exact (congrArg Matrix.det b).trans (hyper_det (one_mul 1) t)
  · exact (congrArg Matrix.det c).trans (hyper_det (by simp) t)

theorem path_zero (i : Fin 3) : path i 0 = 1 := by
  apply Units.ext
  change NormedSpace.exp (((0 : ℝ) : ℂ) • axis i) = 1
  rw [Complex.ofReal_zero,zero_smul,NormedSpace.exp_zero]

def da (i : Fin 3) (a b : ℂ) : ℂ := ![a,b,b * -Complex.I] i
def db (i : Fin 3) (a b : ℂ) : ℂ := ![-b,a,a * Complex.I] i

theorem row_jet (i : Fin 3) (g : GL (Fin 2) ℂ) :
    HasDerivAt (fun t => (g * path i t).val 1 0) (da i (g.val 1 0) (g.val 1 1)) 0 ∧
    HasDerivAt (fun t => (g * path i t).val 1 1) (db i (g.val 1 0) (g.val 1 1)) 0 := by
  let a := g.val 1 0
  let b := g.val 1 1
  have p : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_exp 0).ofReal_comp
  have q : HasDerivAt (fun t : ℝ => (Real.exp (-t) : ℂ)) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp.ofReal_comp
  have m : HasDerivAt (fun t : ℝ => (mid t : ℂ)) 0 0 := by simpa using dmid.ofReal_comp
  have n : HasDerivAt (fun t : ℝ => (gap t : ℂ)) 1 0 := by simpa using dgap.ofReal_comp
  have h0 (t : ℝ) := (which t).1
  have h1 (t : ℝ) := (which t).2.1
  have h2 (t : ℝ) : (path ⟨2,by decide⟩ t).val = hyper Complex.I (-Complex.I) t := (which t).2.2
  fin_cases i
  · simp only [Fin.zero_eta,Units.val_mul,h0,splitExp,Matrix.mul_diagonal]
    exact ⟨(p.const_mul a).congr_deriv (mul_one a),
      (q.const_mul b).congr_deriv (by change b * -1 = -b; ring)⟩
  · simp [Units.val_mul,h1,hyper,Matrix.mul_apply,Fin.sum_univ_two,da,db]
    exact ⟨((m.const_mul a).add (n.const_mul b)).congr_deriv (by simp [b]),
      ((n.const_mul a).add (m.const_mul b)).congr_deriv (by simp [a])⟩
  · have r := (m.const_mul a).add ((n.const_mul (-Complex.I)).const_mul b)
    have s := ((n.const_mul Complex.I).const_mul a).add (m.const_mul b)
    simp only [Units.val_mul,h2,hyper,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨r.congr_deriv (by change _ = b * -Complex.I; ring),
      s.congr_deriv (by change _ = a * Complex.I; ring)⟩

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.row_jet
#print axioms JSP1038.Direct.ComplexVector.path_det
