import SiegelHit

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

theorem transverse (A X : Mat) {C B : ℝ} (c : 0 ≤ C)
    (h : ∀ j, ‖X 0 j‖ ≤ C) (k : ∀ j, ‖(A*X) 0 j‖ ≤ B) :
    ‖A 0 1‖ * ‖X.det‖ ≤ 2*C*B := by
  have e : A 0 1 * X.det = X 0 0 * (A*X) 0 1 - X 0 1 * (A*X) 0 0 := by
    simp only [det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [← norm_mul,e]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (h _) (k _) (norm_nonneg _) c)
    (mul_le_mul (h _) (k _) (norm_nonneg _) c)).trans_eq (by ring)

theorem separation {C r t : ℝ} {x y b : Gi K} {g : RationalGroup K}
    (c : 0 < C) (p : 0 < r) (q : 0 < t) (hx : shape C x) (hy : shape C y)
    (a : balanced C t x) (s : scales r b)
    (e : (JSP1038.diagonal g).2 * x = y * b) (v : InfinitePlace K) :
    ‖v.embedding (line g 1)‖ ≤ 4*C^3*r/t := by
  have m := congrArg (evalArch v) e
  rw [map_mul,map_mul] at m
  have k (j) := mat_est _ _ c.le 0 j (hy v).1 (fun i => column_bound _ p (s v) i j)
  unfold line
  rw [← eval_entry,le_div_iff₀ q]
  have l := transverse (evalArch v (JSP1038.diagonal g).2) _ c.le (hx v).1
    (fun j => by rw [m]; exact k j : ∀ j, ‖(evalArch v (JSP1038.diagonal g).2 *
      evalArch v x) 0 j‖ ≤ 2*C*r)
  apply (mul_le_mul_of_nonneg_left (a v).2 (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left l c.le).trans_eq (by ring)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.transverse
#print axioms JSP1038.Siegel.separation
