import DecayCover

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


omit [NumberField K] in
theorem off_control {C : ℝ} {x : Gi K} (p : 0 < C) (s : shape C x)
    (v : InfinitePlace K) : ‖off (evalArch v x) / size w x‖ ≤ C*(2*C)*(2*C) := by
  have d (A : Mat) (h : A.det ≠ 0) : off A = shear A * (len A : ℂ) := by
    have l := Complex.ofReal_ne_zero.mpr (len_pos h).ne'
    rw [off,shear,← len_sq]; field_simp
  rw [d _ (eval_det _ _),norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (len_pos (eval_det _ _)).le,
    Real.norm_of_nonneg (size_pos w x).le,div_eq_mul_inv]
  have i : (size w x)⁻¹ ≤ 2*C :=
    by simpa only [inv_inv] using! inv_anti₀ (by positivity) (size_control p s w).1
  exact mul_le_mul (mul_le_mul (s v).2.2 (size_control p s v).2
    (len_pos (eval_det _ _)).le p.le) i (inv_nonneg.mpr (size_pos _ _).le) (by positivity)

theorem position_box {C : ℝ} (p : 0 < C) :
    ∃ A : Set (Space w), IsCompact A ∧ ∀ x : Gi K, shape C x →
      ∀ t : ℝ, 1 ≤ t → balanced C t x → retract w (Real.log t) (position w x) ∈ A := by
  let B := max (max (2*Real.log (2*C)) (Real.log C+2*Real.log (2*C))) (C*(2*C)*(2*C))
  have b : C*(2*C)*(2*C) ≤ B := le_max_right _ _
  have k : 0 ≤ B := le_trans (by positivity) b
  refine ⟨Metric.closedBall 0 B,isCompact_closedBall _ _,fun x s t l h => ?_⟩
  have a := log_size p s
  have d := log_det p (one_pos.trans_le l) h
  rw [Metric.mem_closedBall,dist_zero_right]
  simp only [retract,Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg k,Real.norm_eq_abs]
  refine ⟨fun v => ?_,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · change |Real.log (len (evalArch v.val x) / len (evalArch w x))| ≤ _
    rw [Real.log_div (len_pos (eval_det _ _)).ne' (len_pos (eval_det _ _)).ne']
    apply le_trans _ (le_trans (le_max_left _ _) (le_max_left _ _))
    exact (abs_sub _ _).trans ((add_le_add (a v.val) (a w)).trans_eq (by ring))
  · change |Real.log (‖(evalArch v x).det‖ / len (evalArch v x) / len (evalArch w x)) -
      Real.log t| ≤ _
    have z := (norm_pos_iff.mpr (eval_det v x))
    have u := len_pos (eval_det v x)
    rw [Real.log_div (div_pos z u).ne' (len_pos (eval_det _ _)).ne',Real.log_div z.ne' u.ne']
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_left _ _))
    have e := abs_le.mp (d v)
    have f := abs_le.mp (a v)
    have g := abs_le.mp (a w)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact (Complex.abs_re_le_norm _).trans ((off_control w p s v).trans b)
  · exact (Complex.abs_im_le_norm _).trans ((off_control w p s v.val).trans b)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.off_control
#print axioms JSP1038.Siegel.position_box
