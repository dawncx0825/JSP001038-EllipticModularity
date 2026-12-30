import RealPrincipal

/-! Differentiate the actual diagonal one-parameter group in gln's Lie action. -/
noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix RamanujanSelberg
set_option maxHeartbeats 7000000

def diag (t : ℝ) : R := Matrix.diagonal ![Real.exp t, Real.exp (-t)]

theorem exp_diag (t : ℝ) :
    NormedSpace.exp (t • (!![1,0;0,-1] : R)) = diag t := by
  have e : t • (!![1,0;0,-1] : R) = Matrix.diagonal ![t,-t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e,Matrix.exp_diagonal,diag]
  congr 1
  funext i
  rw [Pi.coe_exp]
  fin_cases i <;> simp [Real.exp_eq_exp_ℝ]

theorem det_diag (t : ℝ) : (diag t).det = 1 := by
  rw [diag,det_diagonal,Fin.prod_univ_two]
  simp [← Real.exp_add]

theorem zz (i : Bool) (x : R) : z i x * z (!i) x = (radius x : ℂ) := by
  rw [radius_eq]
  cases i <;> simp [z,signI] <;> ring_nf <;> simp [Complex.I_sq]

theorem nz (i : Bool) (x : R) (h : x.det ≠ 0) : z i x ≠ 0 :=
  left_ne_zero_of_mul ((zz i x).symm ▸ radius_ne x h : z i x * z (!i) x ≠ 0)

theorem reduce (e : ℕ) (i : Bool) (n : ℕ) (x : R) (h : x.det ≠ 0) :
    term e i n x = delta e x.det * (z i x)^n / (z (!i) x)^(n+2) := by
  have hx := nz i x h
  have hy := nz (!i) x h
  rw [term,← zz i x,div_pow,mul_pow]
  simp only [pow_succ]
  field_simp
  ring

theorem dz (i : Bool) (x : R) :
    HasDerivAt (fun t : ℝ => z i (x * diag t)) (-z (!i) x) 0 := by
  have h : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_exp 0).ofReal_comp
  have a : HasDerivAt (fun t : ℝ => (Real.exp (-t) : ℂ)) (1 * (-1)) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp.ofReal_comp
  have p := a.const_mul (x 1 1 : ℂ)
  have q := (h.const_mul (x 1 0 : ℂ)).const_mul (signI i)
  have u := p.add q
  simp only [z,diag,Matrix.mul_diagonal,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_mul]
  have eq : -((x 1 1 : ℂ) + signI (!i) * x 1 0) =
      (x 1 1 : ℂ) * (1 * (-1)) + signI i * ((x 1 0 : ℂ) * 1) := by
    cases i <;> simp [signI] <;> ring
  rw [eq]
  exact u

theorem diag_zero : diag 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag]

theorem step (e : ℕ) (i : Bool) (n : ℕ) :
    lie (.id _) (!![1,0;0,-1] : R) (wave e i n) =
      ((n : ℂ)+2) • wave e i (n+1) - (n : ℂ) • wave e i (n-1) := by
  funext g
  change deriv (fun t : ℝ => term e i n (g.val * NormedSpace.exp (t • (!![1,0;0,-1] : R)))) 0 =
    ((n : ℂ)+2) * term e i (n+1) g.val - (n : ℂ) * term e i (n-1) g.val
  have hd (t : ℝ) : (g.val * diag t).det ≠ 0 := by
    rw [det_mul,det_diag,mul_one]
    exact g.det_ne_zero
  have hn := nz (!i) g.val g.det_ne_zero
  have dn : z (!i) (g.val * diag 0) ^ (n+2) ≠ 0 := by
    rw [diag_zero,mul_one]
    exact pow_ne_zero _ hn
  have h := ((((dz i g.val).pow n).const_mul (delta e g.val.det)).div
    ((dz (!i) g.val).pow (n+2)) dn).deriv
  simp only [Pi.pow_apply,diag_zero,mul_one,Bool.not_not] at h
  simp only [exp_diag,reduce e i n _ (hd _),det_mul,det_diag,mul_one]
  refine h.trans ?_
  rw [reduce _ _ _ _ g.det_ne_zero,reduce _ _ _ _ g.det_ne_zero]
  cases n with
  | zero =>
    norm_num
    field_simp
  | succ n =>
    simp only [show n+1+2-1 = n+2 by omega,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
    field_simp
    ring

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.dz
#print axioms JSP1038.Direct.RealVector.step
