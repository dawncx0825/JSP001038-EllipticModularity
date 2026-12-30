import SiegelDet
import SiegelMoves
import SiegelFinite

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def aligns (U : Level K) (g : RationalGroup K) (x y : G K) :=
  ∃ b : G K, b.1 ∈ U.val ∧ atInfinity b.2 ∧ JSP1038.diagonal g * x = y*b

theorem reverse {U : Level K} {g : RationalGroup K} {x y : G K}
    (h : aligns U g x y) : aligns U g⁻¹ y x := by
  obtain ⟨b,m,i,e⟩ := h
  refine ⟨b⁻¹,U.val.inv_mem m,infinity_inv i,?_⟩
  rw [diag_inv,eq_mul_inv_of_mul_eq e.symm,
    ← mul_assoc,inv_mul_cancel_left]

def hit (U : Level K) (P : Set (Gf K)) (C : ℝ) (g : RationalGroup K) :=
  ∃ (x y : G K) (t u : ℝ), x.1 ∈ P ∧ y.1 ∈ P ∧ shape C x.2 ∧ shape C y.2 ∧
    balanced C t x.2 ∧ balanced C u y.2 ∧ u ≤ t ∧ aligns U g x y

theorem hit_finite (U : Level K) {P : Set (Gf K)} (hp : IsCompact P)
    {C : ℝ} (c : 0 < C) : {g | hit U P C g}.Finite := by
  obtain ⟨S,hs,m⟩ := product_finite hp U
  let B := 4*C^2
  have p : 0 < B := by unfold B; positivity
  obtain ⟨D,_,k⟩ := admissible_bounds hs p
  apply (finite_moves hs p C (C^2 * D^2)).subset
  rintro g ⟨x,y,t,u,a,d,hx,hy,tx,uy,lo,H⟩
  obtain ⟨b',hb',_,e'⟩ := reverse H
  obtain ⟨b,hb,⟨r,hr,s⟩,e⟩ := H
  have f := m x y b g a d hb e
  have i := m y x b' g⁻¹ d a hb' e'
  have ei : (JSP1038.diagonal g⁻¹).2 * y.2 = x.2 * b.2⁻¹ := by
    rw [diag_inv]
    change (JSP1038.diagonal g).2⁻¹ * y.2 = _
    rw [eq_mul_inv_of_mul_eq (show y.2 * b.2 = (JSP1038.diagonal g).2 * x.2 from
      congrArg Prod.snd e.symm),← mul_assoc,inv_mul_cancel_left]
  have h : scales r b.2 := fun v => (s v).1
  have e₀ : (JSP1038.diagonal g).2 * x.2 = y.2 * b.2 := congrArg Prod.snd e
  have j : ∀ l, line g l ∈ bounded S (B*r) :=
    fun l => ⟨f.2 0 l,fun v => row_bound c hr hx hy h e₀ v l⟩
  have j' : ∀ l, line g⁻¹ l ∈ bounded S (B*r⁻¹) :=
    fun l => ⟨i.2 0 l,fun v => row_bound c (inv_pos.mpr hr) hy hx (inverse_scale hr h) ei v l⟩
  have rr := pow_le_pow_left₀ hr.le (k g r hr j j').1 2
  exact ⟨⟨r,hr,j,j'⟩,⟨f.1,determinant_est c h e₀ tx uy lo rr⟩,
    fun z => ⟨f.2 1 0,shear_est hr hx hy h e₀ z⟩⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.reverse
#print axioms JSP1038.Siegel.hit_finite
