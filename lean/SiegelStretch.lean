import SiegelTorus

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def stretch (t : ℝ) : Mat := !![1,0;0,(t : ℂ)]

theorem swap_stretch (v : InfinitePlace K) (t : Fin 2 → ℝ) (z : Gi K) :
    evalArch v ((JSP1038.diagonal flip).2 * ((block K t).2 * z) *
      (block K (fun _ => -t 1)).2) =
    stretch (Real.exp (t 0 - t 1)) * evalArch v ((JSP1038.diagonal flip).2 * z) := by
  have q : (Real.exp (t 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [map_mul,eval_flip,block_eval,Real.exp_sub,Real.exp_neg,
    Complex.ofReal_inv]
  ext i j
  simp only [stretch,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_exp] <;> field_simp

theorem stretched (U : Level K) :
    ∃ P : Set (G K), IsCompact P ∧ ∀ x : G K,
      ∃ (g : RationalGroup K) (y z : G K) (t : ℝ),
        g • Adelic.mk U x = Adelic.mk U y ∧ z ∈ P ∧ 1 ≤ t ∧ y.1 = z.1 ∧
        ∀ v : InfinitePlace K, evalArch v y.2 = stretch t * evalArch v z.2 := by
  obtain ⟨D,k,h⟩ := reduced (K := K)
  let j := JSP1038.diagonal (flip (K := K))
  refine ⟨(j * ·) '' D,k.image (continuous_const.mul continuous_id),fun x => ?_⟩
  obtain ⟨g,t,z,a,m,e⟩ := h x
  let b := block K (fun _ => -t 1)
  refine ⟨flip*g,j * (block K t * z) * b,j*z,Real.exp (t 0 - t 1),?_,⟨_,m,rfl⟩,
    Real.one_le_exp_iff.mpr (sub_nonneg.mpr (a (by decide))),?_,fun v => swap_stretch v t z.2⟩
  · rw [act_mk,diag_mul,mul_assoc,e]
    exact Quot.sound ⟨b,by rw [show b.1 = 1 from block_finite _]; exact U.val.one_mem,
      common_right _,rfl⟩
  · simp only [b,Prod.fst_mul,block_finite,one_mul,mul_one]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.swap_stretch
#print axioms JSP1038.Siegel.stretched
