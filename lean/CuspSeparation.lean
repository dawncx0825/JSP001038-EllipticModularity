import CuspTransverse

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

theorem deep_lower (U : Level K) {P : Set (Gf K)} (hp : IsCompact P)
    {C : ℝ} (c : 0 < C) :
    ∃ T : ℝ, 0 < T ∧ ∀ (g : RationalGroup K) (x y : G K) (t : ℝ),
      T < t → x.1 ∈ P → y.1 ∈ P → shape C x.2 → shape C y.2 →
      balanced C t x.2 → aligns U g x y → line g 1 = 0 := by
  obtain ⟨S,hs,m⟩ := product_finite hp U
  obtain ⟨ε,he,u⟩ := uniform_lower hs
  obtain ⟨D,hd,k⟩ := admissible_bounds hs (show 0 < 4*C^2 by positivity)
  refine ⟨4*C^3*D/ε,by positivity,?_⟩
  intro g x y t ht a d hx hy tx H
  have q : 0 < t := lt_trans (by positivity) ht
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
  have l := (k g r hr (fun j => ⟨f.2 0 j,fun v => row_bound c hr hx hy h e₀ v j⟩)
    (fun j => ⟨i.2 0 j,fun v => row_bound c (inv_pos.mpr hr) hy hx
      (inverse_scale hr h) ei v j⟩)).1
  by_contra z
  have n := u _ (line g 1) ⟨f.2 0 1,separation c hr q hx hy tx h e₀⟩ z
  rw [le_div_iff₀ q,mul_comm ε] at n
  exact (not_lt.mpr (n.trans (mul_le_mul_of_nonneg_left l (by positivity))))
    ((div_lt_iff₀ he).mp ht)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.deep_lower
