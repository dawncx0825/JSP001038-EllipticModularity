import HyperbolicFlow
import RealLie

noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix RamanujanSelberg
set_option maxHeartbeats 5400000

abbrev exchange : R := cross 1 1

theorem z_exchange (i : Bool) (g : R) :
    HasDerivAt (fun t => z (!i) (g * hyper (1 : ℝ) 1 t))
      (-signI i * z i g) 0 := by
  have a := ((dgap.const_mul (g 1 0)).add (dmid.const_mul (g 1 1))).ofReal_comp
  have b := ((dmid.const_mul (g 1 0)).add (dgap.const_mul (g 1 1))).ofReal_comp
  have h := a.add (b.const_mul (signI (!i)))
  simp only [z,Matrix.mul_apply,Fin.sum_univ_two,hyper,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,one_mul]
  refine h.congr_deriv ?_
  cases i <;> simp [signI] <;> ring_nf <;> simp [Complex.I_sq]

def path (X : R) (t : ℝ) : GL (Fin 2) ℝ := (Matrix.isUnit_exp (t • X)).unit

theorem wave_jet (e : ℕ) (i : Bool) (g : GL (Fin 2) ℝ)
    (X : R) (c : ℂ) (det : ∀ t, (path X t).val.det = 1)
    (d : HasDerivAt (fun t => z (!i) (g.val * (path X t).val)) (-c * z i g.val) 0) :
    HasDerivAt (fun t => wave e i 0 (g * path X t)) (c * (2 * wave e i 1 g)) 0 := by
  have id0 : (path X 0).val = 1 := by
    change NormedSpace.exp ((0 : ℝ) • X) = _
    rw [zero_smul,NormedSpace.exp_zero]
  have hn := nz (!i) g.val g.det_ne_zero
  have h₀ : z (!i) (g.val * (path X 0).val)^2 ≠ 0 := by
    rw [id0,mul_one]
    exact pow_ne_zero _ hn
  have q := (hasDerivAt_const (0 : ℝ) (delta e g.val.det)).div (d.pow 2) h₀
  have eq (t : ℝ) : wave e i 0 (g * path X t) =
      delta e g.val.det / z (!i) (g.val * (path X t).val)^2 := by
    rw [wave,reduce _ _ _ _ (g * path X t).det_ne_zero,Units.val_mul,det_mul,det,
      mul_one,pow_zero,mul_one]
  simp only [eq]
  refine q.congr_deriv ?_
  simp only [Pi.pow_apply,id0,mul_one,wave,reduce _ _ _ _ g.det_ne_zero]
  norm_num
  field_simp

theorem jet_H (e : ℕ) (i : Bool) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t => wave e i 0 (g * path (splitH ℝ) t)) (2 * wave e i 1 g) 0 := by
  rw [← one_mul (2 * _)]
  apply wave_jet
  · intro t
    change (NormedSpace.exp (t • (!![1,0;0,-1] : R))).det = 1
    rw [exp_diag,det_diag]
  · change HasDerivAt (fun t : ℝ => z (!i) (g.val * NormedSpace.exp (t • (!![1,0;0,-1] : R)))) _ _
    simp only [exp_diag,neg_one_mul]
    simpa using dz (!i) g.val

theorem jet_S (e : ℕ) (i : Bool) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t => wave e i 0 (g * path exchange t))
      (signI i * (2 * wave e i 1 g)) 0 := by
  have ex (t : ℝ) : (path exchange t).val = hyper 1 1 t :=
    exp_cross real_law (one_mul 1) t
  apply wave_jet
  · intro t; rw [ex,hyper_det (one_mul 1)]
  · simp only [ex]
    exact z_exchange i _

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.jet_H
#print axioms JSP1038.Direct.RealVector.jet_S
