import TestVectors

/-! Real even modes in the normalized induction, with the determinant
factor before the global twist. -/
noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix Tangent
open scoped ContDiff
set_option maxHeartbeats 4800000

abbrev R := Matrix (Fin 2) (Fin 2) ℝ
def radius (x : R) : ℝ := (x * xᵀ) 1 1
def delta (e : ℕ) (d : ℝ) : ℂ := ((d / |d| : ℝ) : ℂ)^e * (Real.sqrt |d| : ℂ)
def signI (i : Bool) : ℂ := if i then Complex.I else -Complex.I
def z (i : Bool) (x : R) : ℂ := x 1 1 + signI i * x 1 0
def term (e : ℕ) (i : Bool) (n : ℕ) (x : R) : ℂ :=
  delta e x.det / radius x * (z i x ^ 2 / radius x)^(n+1)
def wave (e : ℕ) (i : Bool) (n : ℕ) : Functions ℝ := fun g => term e i n g.val

theorem radius_eq (x : R) : radius x = x 1 0 ^ 2 + x 1 1 ^ 2 := by
  simp [radius,Matrix.mul_apply,Fin.sum_univ_two,pow_two]

theorem radius_ne (x : R) (h : x.det ≠ 0) : (radius x : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero,radius_eq]
  intro p
  have a : x 1 0 = 0 := by nlinarith [sq_nonneg (x 1 1)]
  have b : x 1 1 = 0 := by nlinarith [sq_nonneg (x 1 0)]
  apply h
  rw [det_fin_two,a,b]
  ring

theorem delta_mul (e : ℕ) (a b : ℝ) :
    delta e (a*b) = delta e a * delta e b := by
  simp only [delta,abs_mul,Real.sqrt_mul (abs_nonneg a),← div_mul_div_comm,
    Complex.ofReal_mul,mul_pow]
  ring

theorem smooth (e : ℕ) (i : Bool) (n : ℕ) :
    RamanujanSelberg.SmoothAt (.id _) (wave e i n) := by
  intro g
  let F := fun y : Fin 2 → Fin 2 → ℝ => g.val * Matrix.of y
  refine ⟨fun y => term e i n (F y),?_,fun _ => rfl⟩
  intro x hx
  have hn : (F x).det ≠ 0 := by
    rw [show F x = g.val * Matrix.of x from rfl,det_mul]
    exact mul_ne_zero g.det_ne_zero hx
  have entry (a b : Fin 2) : ContDiffAt ℝ ∞ (fun y => F y a b) x := by
    simp only [F,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply]
    fun_prop
  have lift (a b : Fin 2) : ContDiffAt ℝ ∞ (fun y => (F y a b : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (entry a b)
  have hd : ContDiffAt ℝ ∞ (fun y => (F y).det) x := by
    simp only [det_fin_two]
    exact ((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))
  have ha : ContDiffAt ℝ ∞ (fun y => |(F y).det|) x := hd.norm ℝ hn
  have ht : ContDiffAt ℝ ∞ (fun y => delta e (F y).det) x := by
    have h0 := abs_ne_zero.mpr hn
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hd.div ha h0)).pow e).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x (ha.sqrt h0))
  have hr : ContDiffAt ℝ ∞ (fun y => radius (F y)) x := by
    simp only [radius_eq]
    exact ((entry 1 0).pow 2).add ((entry 1 1).pow 2)
  have inv := (Complex.ofRealCLM.contDiff.contDiffAt.comp x hr).inv (radius_ne _ hn)
  have hz : ContDiffAt ℝ ∞ (fun y => z i (F y)) x :=
    (lift 1 1).add ((contDiffAt_const (c := signI i)).mul (lift 1 0))
  simp only [term,div_eq_mul_inv]
  exact ((ht.mul inv).mul (((hz.pow 2).mul inv).pow (n+1))).contDiffWithinAt

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.smooth
