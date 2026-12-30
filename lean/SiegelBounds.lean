import SiegelStretch
import SiegelAdditive
import SiegelLowerAction
import SiegelCompact
import SiegelTransport

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

theorem covering_bounds (U : Level K) :
    ∃ (P : Set (Gf K)) (C : ℝ), IsCompact P ∧ 0 < C ∧ ∀ x : G K,
      ∃ (g : RationalGroup K) (y : G K) (t : ℝ),
        g • Adelic.mk U x = Adelic.mk U y ∧ y.1 ∈ P ∧ 0 < t ∧
        shape C y.2 ∧ balanced C t y.2 := by
  obtain ⟨D,k,m⟩ := stretched U
  obtain ⟨Q,b,h,u⟩ := additive (K := K)
  obtain ⟨C,c,d,o⟩ := on_compact k b
  have p : 0 < C := zero_lt_one.trans_le c
  refine ⟨_,4*C^2,(h.image lower_cont).mul (k.image continuous_fst),by positivity,?_⟩
  intro x
  obtain ⟨g,y,z,t,e,l,r,f,w⟩ := m x
  obtain ⟨a,ha,hb⟩ := u y.2
  let j := JSP1038.diagonal (lower a)
  refine ⟨lower a * g,j*y,t,by rw [mul_smul,e,act_mk],?_,zero_lt_one.trans_le r,?_⟩
  · refine ⟨_,⟨_,ha,rfl⟩,_,⟨_,l,rfl⟩,?_⟩
    change lower (algebraMap K (AF K) a) * z.1 = j.1 * y.1
    rw [← lower_finite,f]
  obtain ⟨s,k'⟩ := o z l
  refine after_tilt (a := fun v => v.embedding a) c r s k' (fun v => ?_) (fun v => ?_)
  · change ‖shear (evalArch v ((JSP1038.diagonal (lower a)).2 * y.2))‖ ≤ C
    rw [shear_add]
    exact (hb v).trans d
  · change evalArch v ((JSP1038.diagonal (lower a)).2 * y.2) = _
    rw [map_mul,lower_arch,w,← mul_assoc]
    congr 1
    ext i j
    simp only [stretch,tilt,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

end JSP1038.Siegel
#print axioms JSP1038.Siegel.covering_bounds
