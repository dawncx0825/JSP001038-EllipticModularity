import HeightScaling
import DecayGrowth

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)



local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

def dilation (a : ℝ) : Space w →L[ℝ] Space w :=
  LinearMap.toContinuousLinearMap {
    toFun := dilateOff w a
    map_add' := by intro x y; simp [dilateOff,smul_add]
    map_smul' := by intro b x; simp [dilateOff,smul_comm a b] }

theorem dilation_le {a : ℝ} (h : 1 ≤ a) : ‖dilation w a‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans h)
  intro s
  change ‖dilateOff w a s‖ ≤ _
  have q : ‖s‖ ≤ a * ‖s‖ := le_mul_of_one_le_left (norm_nonneg _) h
  rw [dilateOff,norm_prod_le_iff,norm_prod_le_iff]
  exact ⟨(norm_fst_le s).trans q,((norm_fst_le s.2).trans (norm_snd_le s)).trans q,
    by rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans h)]
       exact mul_le_mul_of_nonneg_left ((norm_snd_le s.2).trans (norm_snd_le s))
         (zero_le_one.trans h)⟩

theorem dilation_neg {r : ℝ} (h : 0 ≤ r) : ‖dilation w (Real.exp (-r))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro s
  change ‖dilateOff w (Real.exp (-r)) s‖ ≤ _
  rw [one_mul]
  rw [dilateOff,norm_prod_le_iff,norm_prod_le_iff]
  exact ⟨norm_fst_le s,(norm_fst_le s.2).trans (norm_snd_le s),
    by rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
       exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
         (neg_nonpos.mpr h))).trans ((norm_snd_le s.2).trans (norm_snd_le s))⟩

theorem push_raise (r : ℝ) (s : Space w) :
    push w (raiseBy K r) s = dilation w (Real.exp r) := by
  have q : raisePos w r = fun u => dilation w (Real.exp r) u + retract w (-r) 0 := by
    funext u
    change _ = dilateOff w (Real.exp r) u + _
    ext i <;> simp [raisePos,retract,dilateOff]
  rw [push,raise_act,q]
  exact (((dilation w (Real.exp r)).hasFDerivAt (x := s)).add_const _).fderiv

theorem forward_raise (r : ℝ) (x : Gi K) :
    forward w (raiseBy K r * x) = (dilation w (Real.exp r)).comp (forward w x) := by
  rw [forward,push_mul,push_raise]; rfl

theorem inverse_raise (r : ℝ) (x : Gi K) :
    inverse w (raiseBy K r * x) =
      (inverse w x).comp (dilation w (Real.exp (-r))) := by
  rw [inverse,_root_.mul_inv_rev,push_mul,act_eval,inv_mul_cancel_left,raise_inv,push_raise]
  rfl

end JSP1038.Siegel
#print axioms JSP1038.Siegel.dilation_le
#print axioms JSP1038.Siegel.dilation_neg
#print axioms JSP1038.Siegel.push_raise
#print axioms JSP1038.Siegel.forward_raise
#print axioms JSP1038.Siegel.inverse_raise
