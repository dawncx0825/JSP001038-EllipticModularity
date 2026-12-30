import TestVectors

/-! Lowest complex K-types, written as functions on GL₂(ℂ), before twisting.
Conjugating the function reverses the two inducing characters. -/
noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent
open scoped ContDiff
set_option maxHeartbeats 5000000

def radius (x : Mat) : ℂ := (x * star x) 1 1
def phase (x : Mat) : ℂ := x.det / (‖x.det‖ : ℂ)
def poly (i j : Fin 2) (x : Mat) : ℂ :=
  phase x * (star (x 1 i) * star (x 1 j)) / (radius x)^2
def vector (θ : ℂ →+* ℂ) (i : Fin 2) : Functions ℂ :=
  fun g => θ (poly i i g.val)

theorem radius_eq (x : Mat) :
    radius x = x 1 0 * star (x 1 0) + x 1 1 * star (x 1 1) := by
  simp [radius,Matrix.mul_apply,Fin.sum_univ_two,star_eq_conjTranspose]

theorem radius_ne (x : Mat) (h : x.det ≠ 0) : radius x ≠ 0 := by
  rw [radius_eq,Complex.star_def,Complex.mul_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← Complex.ofReal_add]
  have p : ‖x 1 0‖^2 + ‖x 1 1‖^2 ≠ 0 := by
    intro e
    have a : x 1 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x 1 1‖])
    have b : x 1 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x 1 0‖])
    apply h
    rw [det_fin_two,a,b]
    ring
  exact_mod_cast p

theorem phase_mul (x y : Mat) : phase (x*y) = phase x * phase y := by
  rw [phase,phase,phase,det_mul,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem radius_right (g k : Mat) (hk : k ∈ unitaryGroup (Fin 2) ℂ) :
    radius (g*k) = radius g := by
  rw [radius,radius,star_mul,← mul_assoc,mul_assoc g k,mem_unitaryGroup_iff.mp hk,mul_one]

theorem smooth (θ : ℂ →+* ℂ) (ht : ContDiff ℝ ∞ θ) (c : ℂ) (i : Fin 2) :
    RamanujanSelberg.SmoothAt (.id _) (c • vector θ i) := by
  intro g
  let F := fun y : Fin 2 → Fin 2 → ℂ => g.val * Matrix.of y
  refine ⟨fun y => c * θ (poly i i (F y)),?_,fun _ => rfl⟩
  intro x hx
  have hn : (F x).det ≠ 0 := by
    rw [show F x = g.val * Matrix.of x from rfl,det_mul]
    exact mul_ne_zero g.det_ne_zero hx
  have entry (a b : Fin 2) : ContDiffAt ℝ ∞ (fun y => F y a b) x := by
    simp only [F,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply]
    fun_prop
  have hs (a b : Fin 2) : ContDiffAt ℝ ∞ (fun y => star (F y a b)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (entry a b)
  have hd : ContDiffAt ℝ ∞ (fun y => (F y).det) x := by
    simp only [det_fin_two]
    exact ((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))
  have hr : ContDiffAt ℝ ∞ (fun y => radius (F y)) x := by
    simp only [radius_eq]
    exact ((entry 1 0).mul (hs 1 0)).add ((entry 1 1).mul (hs 1 1))
  have hm : ContDiffAt ℝ ∞ (fun y => (‖(F y).det‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hd.norm ℂ hn)
  have hden : (‖(F x).det‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have hp : ContDiffAt ℝ ∞ (fun y => phase (F y)) x := by
    simp only [phase,div_eq_mul_inv]
    exact hd.mul (hm.inv hden)
  have h : ContDiffAt ℝ ∞ (fun y => poly i i (F y)) x := by
    simp only [poly,div_eq_mul_inv]
    exact (hp.mul ((hs 1 i).mul (hs 1 i))).mul ((hr.pow 2).inv (pow_ne_zero _ (radius_ne _ hn)))
  exact ((contDiffAt_const (c := c)).mul (ht.contDiffAt.comp x h)).contDiffWithinAt

theorem finite (θ : ℂ →+* ℂ) (c : ℂ) (i : Fin 2) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {f' | ∃ k : GL (Fin 2) ℂ, k.val ∈ unitaryGroup _ ℂ ∧
        f' = fun g => (c • vector θ i) (g * k)}) := by
  let p : Fin 2 × Fin 2 → Functions ℂ := fun a g => θ (poly a.1 a.2 g.val)
  let V := Submodule.span ℂ (Set.range p)
  let : FiniteDimensional ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range p)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  let a := fun j => star (k.val j i)
  let B := fun j l => c * θ (phase k.val * (a j * a l))
  have mem (j l) : B j l • p (j,l) ∈ V :=
    V.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  have e : (fun g => (c • vector θ i) (g*k)) =
      B 0 0 • p (0,0) + B 0 1 • p (0,1) + B 1 0 • p (1,0) + B 1 1 • p (1,1) := by
    funext g
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vector,p,B,a,poly,Units.val_mul,
      radius_right g.val k.val hk,phase_mul,Matrix.mul_apply,Fin.sum_univ_two,
      star_add,star_mul,map_add,map_mul,map_div₀,map_pow]
    ring
  rw [e]
  exact V.add_mem (V.add_mem (V.add_mem (mem 0 0) (mem 0 1)) (mem 1 0)) (mem 1 1)

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.smooth
#print axioms JSP1038.Direct.ComplexVector.finite
