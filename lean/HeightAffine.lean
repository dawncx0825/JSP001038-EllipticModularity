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


def baseLog (s : Space w) (v : InfinitePlace K) : ℝ :=
  if h : v = w then 0 else s.1 ⟨v,h⟩


local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

def slope : Space w →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun s => (∑ v : InfinitePlace K, (v.mult : ℝ) * (s.2.1 v - baseLog w s v)) / weight K
    map_add' := by
      intro a b
      simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply,← add_div,← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      unfold baseLog
      split
      · ring
      · simp only [Prod.fst_add,Pi.add_apply]; ring
    map_smul' := by
      intro c a
      simp only [RingHom.id_apply,
        smul_eq_mul,← mul_div_assoc,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      unfold baseLog
      split
      · change _ * (c * a.2.1 v - 0) = _
        ring
      · next h =>
          change _ * (c * a.2.1 v - c * a.1 ⟨v,h⟩) = _
          ring }

omit [NumberField K] in
theorem root_section (e : Tag K) (s : Space w) (v : InfinitePlace K) :
    rootLog (evalArch v (sectionAt w e s)) = s.2.1 v - baseLog w s v := by
  obtain ⟨a,_,h,_⟩ := section_values w e s v
  have d : ‖(evalArch v (sectionAt w e s)).det‖ = Real.exp (s.2.1 v) * lengthAt w s v := by
    rw [← a,← h,height,div_mul_cancel₀ _ (len_pos (eval_det _ _)).ne']
  rw [rootLog,len_real,d,a,Real.log_mul (Real.exp_pos _).ne' (length_pos w s v).ne',
    Real.log_exp,Real.log_pow,Nat.cast_ofNat]
  have q : Real.log (lengthAt w s v) = baseLog w s v := by
    unfold lengthAt baseLog
    split <;> simp
  rw [q]
  ring

theorem peak_panel (y : Gf K) (e : Tag K) (s : Space w) :
    peak U (panel w y e s) = slope w s - correction U y / weight K := by
  simp only [peak,Siegel.altitude,panel,root_section,sub_div]
  rfl

end JSP1038.Siegel
#print axioms JSP1038.Siegel.root_section
#print axioms JSP1038.Siegel.peak_panel
