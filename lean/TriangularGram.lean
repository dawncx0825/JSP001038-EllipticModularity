import TriangularLift

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] (w : InfinitePlace K)

theorem length_pos_eval (x : Gi K) (v : InfinitePlace K) :
    lengthAt w (position w x) v = len (evalArch v x) / size w x := by
  unfold lengthAt
  split
  · next e => subst v; exact (div_self (size_pos w x).ne').symm
  · exact Real.exp_log (div_pos (len_pos (eval_det _ _)) (size_pos _ _))

theorem lower_pos_eval (x : Gi K) (v : InfinitePlace K) :
    lowerAt w (position w x) v = off (evalArch v x) / size w x := by
  apply Complex.ext
  · rfl
  · simp only [lowerAt,position]
    split
    · rfl
    · next e =>
        have r : v.IsReal := by simpa using e
        have h : conj (off (evalArch v x) / size w x) = off (evalArch v x) / size w x := by
          rw [map_div₀,real_off _ r,Complex.conj_ofReal]
        exact (Complex.conj_eq_iff_im.mp h).symm

theorem matrix_eval (e : Tag K) (x : Gi K) (v : InfinitePlace K) :
    matrix w e (position w x) v = (size w x : ℂ)⁻¹ •
      tri (len (evalArch v x)) (off (evalArch v x)) (height (evalArch v x)) (e.val v) := by
  rw [matrix,length_pos_eval,lower_pos_eval]
  have a : Real.exp ((position w x).2.1 v) = height (evalArch v x) / size w x :=
    Real.exp_log (div_pos (height_pos (eval_det _ _)) (size_pos _ _))
  rw [a,tri_scale]

theorem matrix_form (e : Tag K) (x : Gi K) (v : InfinitePlace K) :
    form (matrix w e (position w x) v) = ((size w x : ℂ)⁻¹)^2 • form (evalArch v x) := by
  rw [matrix_eval,form,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,← sq,← form,
    reconstruct (eval_det _ _) (phase_norm _ _)]

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.matrix_form
