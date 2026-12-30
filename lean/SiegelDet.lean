import SiegelArch

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def balanced (C t : ℝ) (x : Gi K) :=
  ∀ v : InfinitePlace K, ‖(evalArch v x).det‖ ≤ C*t ∧ t ≤ C*‖(evalArch v x).det‖

variable {C r : ℝ} {x y b : Gi K} {g : RationalGroup K}
    (c : 0 < C) (p : 0 < r) (hx : shape C x) (hy : shape C y)
    (s : scales r b) (e : (JSP1038.diagonal g).2 * x = y * b)

include p hx hy s e in
theorem shear_est (z : line g 1 = 0) (v : InfinitePlace K) :
    ‖v.embedding (g.val 1 0)‖ ≤
      ‖v.embedding (line g 0)‖ * C + ‖v.embedding (g.val 1 1)‖ * C := by
  let A := evalArch v (JSP1038.diagonal g).2
  have k : A 0 1 = 0 := (eval_entry v g 0 1).trans ((congrArg v.embedding z).trans (map_zero _))
  have h := shear_lower A (evalArch v x) (eval_det _ _) (eval_det _ _) k
  have m : A * evalArch v x = evalArch v y * evalArch v b := by
    simpa only [map_mul] using congrArg (evalArch v) e
  rw [m,shear_right _ _ p (s v)] at h
  dsimp only [A] at h
  unfold line
  rw [← eval_entry,← eval_entry,← eval_entry,h]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hy v).2.2 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hx v).2.2 (norm_nonneg _))

include c s e in
theorem determinant_est {u t D : ℝ} (l : balanced C t x) (k : balanced C u y) (a : u ≤ t)
    (d : r^2 ≤ D) (v : InfinitePlace K) :
    ‖v.embedding g.val.det‖ ≤ C^2 * D := by
  have m := congrArg (fun z => ‖(evalArch v z).det‖) e
  have q : (evalArch v (JSP1038.diagonal g).2).det = v.embedding g.val.det := by
    simp only [det_fin_two,eval_entry,map_sub,map_mul]
  simp only [map_mul,det_mul,norm_mul,q,gram_det _ _ (s v)] at m
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (eval_det v x))
  rw [m]
  calc
    _ ≤ (C*(C*‖(evalArch v x).det‖))*D :=
      mul_le_mul ((k v).1.trans (mul_le_mul_of_nonneg_left (a.trans (l v).2) c.le)) d
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

end JSP1038.Siegel
#print axioms JSP1038.Siegel.shear_est
#print axioms JSP1038.Siegel.determinant_est
