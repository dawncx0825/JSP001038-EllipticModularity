import RealIntegral

/-! Direct verification of the full translated discrete block condition. -/
noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix Real ArchimedeanLanglandsParameter
set_option maxHeartbeats 6000000

def coord (i : Bool) (g : R) : ℂ := g 0 1 + signI i * g 0 0

theorem wronskian (i : Bool) (g : GL (Fin 2) ℝ) :
    z i g.val * coord (!i) g.val - coord i g.val * z (!i) g.val ≠ 0 := by
  have eq : z i g.val * coord (!i) g.val - coord i g.val * z (!i) g.val =
      -2 * signI i * g.val.det := by
    cases i <;> simp [z,coord,signI,det_fin_two] <;> ring
  rw [eq]
  have h : signI i ≠ 0 := by cases i <;> simp [signI]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h) (Complex.ofReal_ne_zero.mpr g.det_ne_zero)

theorem discrete (e : ℕ) (i : Bool) (n : ℕ) :
    DiscreteSeriesBlockCondition 0 1 1 (wave e i n) := by
  intro r hr m g hm
  have mat (t : ℝ) : (r t).val =
      !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
    rw [hr]
    ext j l
    fin_cases j <;> fin_cases l <;> simp
  have det1 (t : ℝ) : (r t).val.det = 1 := by
    rw [mat,det_fin_two]
    change Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1
    nlinarith [Real.sin_sq_add_cos_sq t]
  have he (a : Bool) (t : ℝ) : z a (r t * g).val =
      osc (z a g.val) (coord a g.val) t := by
    rw [Units.val_mul,mat]
    simp [osc,z,coord,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hn (t : ℝ) : osc (z (!i) g.val) (coord (!i) g.val) t ≠ 0 := by
    rw [← he]
    exact nz _ _ (r t * g).det_ne_zero
  have hw (t : ℝ) : wave e i n (r t * g) =
      delta e g.val.det * osc (z i g.val) (coord i g.val) t ^ n /
        osc (z (!i) g.val) (coord (!i) g.val) t ^ (n+2) := by
    rw [wave,reduce e i n _ (r t * g).det_ne_zero,he,he,Units.val_mul,det_mul,det1,one_mul]
  simp only [hw]
  exact low _ _ _ _ _ (wronskian i g) n hn m hm

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.discrete
