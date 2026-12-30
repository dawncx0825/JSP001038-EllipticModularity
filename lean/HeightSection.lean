import HeightNormalize

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


theorem section_raise (e : Tag K) (s : Space w) (r : ℝ) :
    sectionAt w e s = sectionAt w e (retract w r s) * raiseBy K r := by
  apply arch_ext
  intro v
  rw [map_mul,raise_eval,eval_section,eval_section,matrix,matrix]
  change _ = tri (lengthAt w s v) (lowerAt w s v) (Real.exp (s.2.1 v-r)) _ * _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri,stretch,Matrix.mul_apply,Fin.sum_univ_two,Real.exp_sub,-Complex.ofReal_exp]
  field_simp

theorem scaled_shape {C : ℝ} {x : Gi K} (s : shape C x) (a : balanced C 1 x)
    (h : ∀ v, evalArch v x 0 1 = 0) {r : ℝ} (p : 0 ≤ r) :
    shape C (x * raiseBy K r) ∧ balanced C (Real.exp r) (x * raiseBy K r) := by
  constructor
  · intro v
    rw [map_mul,raise_eval,_root_.mul_inv_rev,raise_inv,map_mul,raise_eval]
    have e (j) : (evalArch v x * stretch (Real.exp r)) 0 j = evalArch v x 0 j := by
      fin_cases j <;> simp [stretch,Matrix.mul_apply,Fin.sum_univ_two,h]
    refine ⟨fun j => ?_,?_,?_⟩
    · rw [e]; exact (s v).1 j
    · intro i j
      fin_cases i
      · simpa [stretch,Matrix.mul_apply,Fin.sum_univ_two] using (s v).2.1 0 j
      · simp only [Fin.mk_one]
        have g : (stretch (Real.exp (-r)) * evalArch v x⁻¹) 1 j =
            (Real.exp (-r) : ℂ) * evalArch v x⁻¹ 1 j := by
          simp [stretch,Matrix.mul_apply,Fin.sum_univ_two]
        rw [g,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr p))).trans ((s v).2.1 1 j)
    · have k : shear (evalArch v x * stretch (Real.exp r)) = shear (evalArch v x) := by
        simp [shear,form,stretch,Matrix.mul_apply,Fin.sum_univ_two,h]
      rw [k]
      exact (s v).2.2
  · intro v
    have g (t) : (stretch t).det = (t : ℂ) := by simp [stretch,det_fin_two]
    rw [map_mul,raise_eval,det_mul,norm_mul,g,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
    obtain ⟨a,b⟩ := a v
    rw [mul_one] at a
    exact ⟨mul_le_mul_of_nonneg_right a (Real.exp_pos _).le,
      le_mul_of_one_le_left (Real.exp_pos _).le b⟩


local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

theorem clip_shape (S : EndData U) (y : Gf K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x t, inside S y x t →
      let z := sectionAt w (tag x) (clipAt w S n y (tag x) (position w x))
      shape C z ∧ balanced C (Real.exp (depth S y n x t)) z := by
  obtain ⟨A,k,h⟩ := clip_box w S y
  let := tags_finite (K := K)
  let P := ⋃ e : Tag K, (fun s => (y,sectionAt w e s)) '' A
  have c : IsCompact P := isCompact_iUnion fun e =>
    k.image (continuous_const.prodMk (section_cont w e))
  obtain ⟨C,p,_,b⟩ := on_compact c 1
  refine ⟨C,one_pos.trans_le p,fun n x t a => ?_⟩
  dsimp only
  rw [section_raise w _ _ (depth S y n x t)]
  obtain ⟨q,m⟩ := b _ (Set.mem_iUnion.mpr ⟨tag x,_,h n x t a,rfl⟩)
  exact scaled_shape q m (fun v => by dsimp only; rw [eval_section]; rfl) (le_max_left _ _)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.section_raise
#print axioms JSP1038.Siegel.scaled_shape
#print axioms JSP1038.Siegel.clip_shape
