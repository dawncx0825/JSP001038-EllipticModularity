import TriangularTransport

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

omit [NumberField K] in
theorem position_one : position w 1 = 0 := by
  simp [position,size,len,form,height,off]
  exact ⟨rfl,rfl,rfl⟩

def shape (v : InfinitePlace K) (s : Space w) : Mat :=
  (((lengthAt w s v : ℂ) * (Real.exp (s.2.1 v) : ℂ))⁻¹) •
    form (matrix w (tag 1) s v)

omit [NumberField K] in
theorem shape_eval (v : InfinitePlace K) (x : Gi K) :
    shape w v (position w x) =
      (‖(evalArch v x).det‖ : ℂ)⁻¹ • form (evalArch v x) := by
  have a : Real.exp ((position w x).2.1 v) = height (evalArch v x) / size w x :=
    Real.exp_log (div_pos (height_pos (eval_det _ _)) (size_pos _ _))
  have k := Complex.ofReal_ne_zero.mpr (size_pos w x).ne'
  have l := Complex.ofReal_ne_zero.mpr (len_pos (eval_det v x)).ne'
  rw [shape,matrix_form,length_pos_eval,a,height,smul_smul]
  simp only [Complex.ofReal_div]
  congr 1
  field_simp

omit [NumberField K] in
theorem shape_act (v : InfinitePlace K) (g : Gi K) (hg : atInfinity g) (s : Space w) :
    shape w v (act w g s) * evalArch v g = evalArch v g * shape w v s := by
  obtain ⟨r,hr,h⟩ := hg
  have u : (evalArch v g)ᴴ * evalArch v g = (r : ℂ)^2 • (1 : Mat) := (h v).1
  have e := gram_det _ _ u
  have hs := pos_section w (tag 1) s
  rw [← hs,act_eval,shape_eval,shape_eval,map_mul,det_mul,norm_mul,e,Complex.ofReal_mul,
    Complex.ofReal_pow,mul_form,Matrix.smul_mul,mul_assoc,u,Matrix.mul_smul,mul_one,
    Matrix.mul_smul,smul_smul]
  congr 1
  have k := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.position_one
#print axioms JSP1038.Flat.Triangle.shape_eval
#print axioms JSP1038.Flat.Triangle.shape_act
