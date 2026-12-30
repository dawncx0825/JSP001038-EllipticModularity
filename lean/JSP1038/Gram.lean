import JSP1038.RightTopology

/-! Two by two Gram coordinates, with a separate determinant sign. -/
noncomputable section
namespace JSP1038.Adelic.Gram
open Matrix Tangent
open scoped ComplexConjugate

def form (A : Mat) := A * Aᴴ
def len (A : Mat) := Real.sqrt ((form A 0 0).re)
def off (A : Mat) := form A 1 0 / (len A : ℂ)
def height (A : Mat) := ‖A.det‖ / len A
def tri (a : ℝ) (z : ℂ) (b : ℝ) (e : ℂ) : Mat :=
  !![(a : ℂ),0; z,(b : ℂ)*e]

theorem swap {A : Mat} {c : ℂ} (h : c ≠ 0) (u : Aᴴ * A = c • (1 : Mat)) :
    form A = c • (1 : Mat) := by
  have i : (c⁻¹ • Aᴴ) * A = 1 := by
    rw [Matrix.smul_mul,u,inv_smul_smul₀ h]
  have j := mul_eq_one_comm.mp i
  rw [Matrix.mul_smul] at j
  exact (inv_smul_eq_iff₀ h).mp j

theorem mul_form (A B : Mat) : form (A * B) = A * form B * Aᴴ := by
  simp only [form,conjTranspose_mul,mul_assoc]

theorem diag (A : Mat) : form A 0 0 =
    ((‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 : ℝ) : ℂ) := by
  simp [form,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem len_sq (A : Mat) : (len A : ℂ) ^ 2 = form A 0 0 := by
  rw [len,← Complex.ofReal_pow, diag,Complex.ofReal_re,Real.sq_sqrt (by positivity)]

theorem len_pos {A : Mat} (h : A.det ≠ 0) : 0 < len A := by
  rw [len,diag,Complex.ofReal_re,Real.sqrt_pos]
  by_cases a : A 0 0 = 0
  · have b : A 0 1 ≠ 0 := fun e => h (by simp [det_fin_two,a,e])
    positivity
  · positivity

theorem height_pos {A : Mat} (h : A.det ≠ 0) : 0 < height A :=
  div_pos (norm_pos_iff.mpr h) (len_pos h)

theorem tri_det (a : ℝ) (z : ℂ) (b : ℝ) (e : ℂ) :
    (tri a z b e).det = a * (b * e) := by simp [tri,det_fin_two]

theorem tri_scale (a : ℝ) (z : ℂ) (b : ℝ) (e : ℂ) (r : ℝ) :
    tri (a/r) (z/r) (b/r) e = (r : ℂ)⁻¹ • tri a z b e := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tri,div_eq_mul_inv] <;> ring

theorem reconstruct_det {A : Mat} (ha : A.det ≠ 0) (e : ℂ) :
    (tri (len A) (off A) (height A) e).det = (‖A.det‖ : ℂ) * e := by
  have h : (len A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (len_pos ha).ne'
  rw [tri_det,height,Complex.ofReal_div,← _root_.mul_assoc,mul_div_cancel₀ _ h]

theorem form_det (A : Mat) : (form A).det = (‖A.det‖ : ℂ)^2 := by
  rw [form,det_mul,det_conjTranspose,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

theorem same_form {A B : Mat} (ha : A.det ≠ 0) (h : ‖B.det‖ = ‖A.det‖)
    (d : form B 0 0 = form A 0 0) (z : form B 1 0 = form A 1 0) : form B = form A := by
  have c (M : Mat) : star (form M 1 0) = form M 0 1 := by
    change (form M)ᴴ 0 1 = _
    rw [form,conjTranspose_mul,conjTranspose_conjTranspose]
  have w := (c B).symm.trans ((congrArg star z).trans (c A))
  have e : (form B).det = (form A).det := by rw [form_det,form_det,h]
  rw [det_fin_two,det_fin_two,d,w,z] at e
  have p : form A 0 0 ≠ 0 := by
    rw [← len_sq]; exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (len_pos ha).ne')
  have r := mul_left_cancel₀ p (sub_left_inj.mp e)
  ext i j
  fin_cases i <;> fin_cases j
  · exact d
  · exact w
  · exact z
  · exact r

theorem reconstruct {A : Mat} (ha : A.det ≠ 0) {e : ℂ} (he : ‖e‖ = 1) :
    form (tri (len A) (off A) (height A) e) = form A := by
  have h : (len A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (len_pos ha).ne'
  apply same_form ha
  · rw [reconstruct_det ha,norm_mul,he,mul_one,Complex.norm_real,norm_norm]
  · rw [← len_sq A]
    simp [form,tri,Matrix.mul_apply,Fin.sum_univ_two,sq]
  · unfold off
    simp [form,tri,Matrix.mul_apply,Fin.sum_univ_two,div_mul_cancel₀ _ h]

theorem scale (A B : Mat) {r : ℝ} (hr : 0 < r)
    (hu : Bᴴ * B = (r : ℂ)^2 • (1 : Mat)) :
    len (A*B) = len A * r ∧ off (A*B) = off A * r ∧ height (A*B) = height A * r := by
  have k := Complex.ofReal_ne_zero.mpr hr.ne'
  have f : form (A*B) = (r : ℂ)^2 • form A := by
    rw [mul_form,swap (pow_ne_zero 2 k) hu,Matrix.mul_smul,mul_one,Matrix.smul_mul,form]
  have p : len (A*B) = len A * r := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr.le)).mp
    change len (A*B) ^ 2 = (len A * r)^2
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow,len_sq,len_sq,
      f,Matrix.smul_apply,smul_eq_mul,_root_.mul_comm]
  refine ⟨p,?_,?_⟩
  · rw [off,off,p,f,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    rw [div_eq_mul_inv,div_eq_mul_inv,_root_.mul_inv_rev]
    field_simp
  · rw [height,height,p,det_mul,norm_mul,gram_det _ _ hu]
    field_simp
end JSP1038.Adelic.Gram
