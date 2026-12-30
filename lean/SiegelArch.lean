import SiegelShear
import SiegelRows

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def shape (C : ℝ) (x : Gi K) :=
  ∀ v : InfinitePlace K, (∀ j, ‖evalArch v x 0 j‖ ≤ C) ∧
    (∀ i j, ‖evalArch v x⁻¹ i j‖ ≤ C) ∧ ‖shear (evalArch v x)‖ ≤ C

def scales (r : ℝ) (b : Gi K) :=
  ∀ v : InfinitePlace K, (evalArch v b)ᴴ * evalArch v b = (r^2 : ℂ) • (1 : Mat)

omit [NumberField K] in
theorem inverse_scale {r : ℝ} {b : Gi K} (p : 0 < r) (h : scales r b) :
    scales r⁻¹ b⁻¹ := by
  intro v
  have gg : evalArch v b * evalArch v b⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have e := congrArg (fun A : Mat => (evalArch v b⁻¹)ᴴ * A * evalArch v b⁻¹) (h v)
  rw [← mul_assoc,← conjTranspose_mul,gg,conjTranspose_one,one_mul,gg,
    Matrix.mul_smul,mul_one,Matrix.smul_mul] at e
  rw [Complex.ofReal_inv,inv_pow]
  exact (inv_smul_eq_iff₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr p.ne'))).mpr e |>.symm

theorem eval_entry (v : InfinitePlace K) (g : RationalGroup K) (i j : Fin 2) :
    evalArch v (JSP1038.diagonal g).2 i j = v.embedding (g.val i j) :=
  congrFun (congrArg Prod.snd (entry_diag (i,j) g)) v

theorem mat_est (A B : Mat) {a b : ℝ} (ha : 0 ≤ a) (i j : Fin 2)
    (h : ∀ k, ‖A i k‖ ≤ a) (k : ∀ l, ‖B l j‖ ≤ b) :
    ‖(A*B) i j‖ ≤ 2*a*b := by
  have e (l) : ‖A i l * B l j‖ ≤ a*b := by
    rw [norm_mul]
    exact mul_le_mul (h l) (k l) (norm_nonneg _) ha
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (e 0) (e 1)).trans_eq (by ring))

theorem row_bound {C r : ℝ} {x y b : Gi K} {g : RationalGroup K}
    (c : 0 < C) (p : 0 < r) (hx : shape C x) (hy : shape C y)
    (s : scales r b) (e : (JSP1038.diagonal g).2 * x = y * b)
    (v : InfinitePlace K) (j : Fin 2) :
    ‖v.embedding (line g j)‖ ≤ (4*C^2)*r := by
  have m := congrArg (evalArch v) ((eq_mul_inv_of_mul_eq e) :
    (JSP1038.diagonal g).2 = y * b * x⁻¹)
  rw [map_mul,map_mul] at m
  unfold line
  rw [← eval_entry,m]
  have a (k) := mat_est _ _ c.le 0 k (hy v).1 (fun l => column_bound _ p (s v) l k)
  exact (mat_est _ _ (show 0 ≤ 2*C*r by positivity) 0 j a (fun l => (hx v).2.1 l j)).trans_eq (by ring)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.inverse_scale
#print axioms JSP1038.Siegel.row_bound
