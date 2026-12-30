import HeightBox

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


def raiseBy (K : Type) [Field K] [NumberField K] (r : ℝ) : Gi K := (block K ![0,r]).2

omit [NumberField K] in
theorem arch_ext {x y : Gi K} (h : ∀ v, evalArch v x = evalArch v y) : x = y := by
  funext v
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (InfinitePlace.Completion.isometry_extensionEmbedding v).injective
    (congrArg (fun m => m i j) (h v))

theorem raise_eval (r : ℝ) (v : InfinitePlace K) :
    evalArch v (raiseBy K r) = stretch (Real.exp r) := by
  rw [raiseBy,block_eval]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stretch]

theorem raise_inv (r : ℝ) : (raiseBy K r)⁻¹ = raiseBy K (-r) := by
  apply inv_eq_of_mul_eq_one_right
  apply arch_ext
  intro v
  rw [map_mul,raise_eval,raise_eval,map_one,Real.exp_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stretch,Matrix.mul_apply,Fin.sum_univ_two,
    Complex.ofReal_inv,-Complex.ofReal_exp,(Real.exp_pos r).ne']

def dilateOff (a : ℝ) (s : Space w) : Space w := (s.1,s.2.1,a • s.2.2)

def raisePos (r : ℝ) (s : Space w) : Space w := retract w (-r) (dilateOff w (Real.exp r) s)

omit [NumberField K] in
theorem lower_dilate (a : ℝ) (s : Space w) (v : InfinitePlace K) :
    lowerAt w (dilateOff w a s) v = a * lowerAt w s v := by
  apply Complex.ext
  · simp [lowerAt,dilateOff]
  · by_cases h : v.IsComplex <;> simp [lowerAt,dilateOff,h]

theorem raise_section (r : ℝ) (e : Tag K) (s : Space w) :
    raiseBy K r * sectionAt w e s = sectionAt w e (raisePos w r s) := by
  apply arch_ext
  intro v
  rw [map_mul,raise_eval,eval_section,eval_section,matrix,matrix]
  change _ = tri (lengthAt w s v) (lowerAt w (dilateOff w (Real.exp r) s) v)
    (Real.exp (s.2.1 v - -r)) (e.val v)
  rw [lower_dilate,sub_neg_eq_add,Real.exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stretch,tri,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem raise_act (r : ℝ) : Triangle.act w (raiseBy K r) = raisePos w r := by
  funext s
  rw [Triangle.act,raise_section,pos_section]

omit [NumberField K] in
theorem raisePos_cancel (r : ℝ) (s : Space w) :
    raisePos w r (dilateOff w (Real.exp (-r)) (retract w r s)) = s := by
  simp [raisePos,retract,dilateOff,smul_smul,Real.exp_neg,(Real.exp_pos r).ne']

end JSP1038.Siegel
#print axioms JSP1038.Siegel.raise_inv
#print axioms JSP1038.Siegel.raise_section
#print axioms JSP1038.Siegel.raise_act
#print axioms JSP1038.Siegel.raisePos_cancel
