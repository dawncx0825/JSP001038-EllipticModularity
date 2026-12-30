import Mathlib

noncomputable section
namespace JSP1038.Siegel
open NumberField
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000

section
variable {H X : Type} [Group H] [MulAction H X] (c : H → ℝ)

theorem torsor_offset (m : ∀ g h, c (g*h) = c g + c h)
    (s : ∀ g (x : X), g • x = x → c g = 0) :
    ∃ p : X → ℝ, ∀ g : H, ∀ x : X, p (g • x) = c g + p x := by
  let q := MulAction.orbitRel.Quotient H X
  let f : X → q := fun x => Quotient.mk (MulAction.orbitRel H X) x
  have b (x : X) : ∃ g : H, g • (f x).out = x :=
    Quotient.exact (Quotient.out_eq (f x)).symm
  choose a ha using b
  refine ⟨fun x => c (a x),fun g x => ?_⟩
  have e : f (g • x) = f x := Quotient.sound (show MulAction.orbitRel H X (g • x) x from ⟨g,rfl⟩)
  have l := ha (g • x)
  rw [e] at l
  have k := s ((a (g • x))⁻¹ * (g * a x)) (f x).out (by
    rw [mul_smul,mul_smul,ha,inv_smul_eq_iff,l])
  have t := m (a (g • x)) ((a (g • x))⁻¹ * (g * a x))
  rw [mul_inv_cancel_left,k,add_zero,m] at t
  exact t.symm

end

end JSP1038.Siegel
#print axioms JSP1038.Siegel.torsor_offset
