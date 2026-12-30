import Probe
import Functoriality.Statements.ArchimedeanParameters.Statement

/-! Both orders at a complex place. Left translation by the Weyl element
changes the left torus character and commutes with all right translations. -/
noncomputable section
namespace JSP1038.Direct
open JSP1038.Compact Tangent ArchimedeanLanglandsParameter Matrix
set_option maxHeartbeats 3000000

def weyl : SU :=
  ⟨!![0,-1;1,0],by
    rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff,det_fin_two]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply,Fin.sum_univ_two,star_eq_conjTranspose]
    · norm_num⟩

def inverseUnit (z : T) : T := ⟨star z.val,by rw [star_star,mul_comm,z.property]⟩

theorem conjugate (z : T) : weyl * torus z = torus (inverseUnit z) * weyl := by
  apply Subtype.ext
  change (!![0,-1;1,0] : Mat) * Matrix.diagonal ![z.val,star z.val] =
    Matrix.diagonal ![star z.val,star (star z.val)] * !![0,-1;1,0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_diagonal,diagonal_mul]

def angular (l : Fin 2 → ℤ) (z : T) : ℂ :=
  complexQuasiCharacter (l 0) (-1/2) z.val *
  complexQuasiCharacter (l 1) (-1/2) (star z.val)

theorem norm_unit (z : T) : ‖z.val‖ = 1 := by
  have h := congrArg norm z.property
  rw [norm_mul,norm_star,norm_one] at h
  nlinarith [norm_nonneg z.val]

theorem orders (z : T) :
    angular ![1,-1] z = weight z ∧ angular ![-1,1] z = weight (inverseUnit z) := by
  have h : (star z.val)⁻¹ = z.val := inv_eq_of_mul_eq_one_left z.property
  have g : z.val⁻¹ = star z.val := inv_eq_of_mul_eq_one_right z.property
  simp [angular,weight,inverseUnit,complexQuasiCharacter,norm_unit,g]
  exact .inl h

abbrev CW := induced torus weight adjoint
def view (a : SU) : CW →ₗ[ℂ] (SU → ℂ) where
  toFun f g := Probe.complexEval f (a * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem view_inj (a : SU) : Function.Injective (view a) := by
  intro x y h
  apply Probe.complex_inj
  funext g
  have e := congrFun h (a⁻¹ * g)
  change Probe.complexEval x (a * (a⁻¹ * g)) = Probe.complexEval y (a * (a⁻¹ * g)) at e
  rwa [mul_inv_cancel_left] at e

theorem compact_order (l : Fin 2 → ℤ)
    (p : (l 0 = 1 ∧ l 1 = -1) ∨ (l 0 = -1 ∧ l 1 = 1)) :
    ∃ a : SU, Function.Injective (view a) ∧
      ∀ (f : CW) (z : T) (g : SU), view a f (torus z * g) = angular l z * view a f g := by
  rcases p with h|h
  · have e : l = ![1,-1] := by funext i; fin_cases i; exact h.1; exact h.2
    refine ⟨1,view_inj 1,fun f z g => ?_⟩
    change Probe.complexEval f (1 * _) = _ * Probe.complexEval f (1 * _)
    rw [one_mul,one_mul,e,(orders z).1]
    exact f.property z g _
  · have e : l = ![-1,1] := by funext i; fin_cases i; exact h.1; exact h.2
    refine ⟨weyl,view_inj weyl,fun f z g => ?_⟩
    change Probe.complexEval f (weyl * _) = _ * Probe.complexEval f (weyl * _)
    rw [← mul_assoc,conjugate,mul_assoc,e,(orders z).2]
    exact f.property (inverseUnit z) (weyl * g) _

end JSP1038.Direct
#print axioms JSP1038.Direct.compact_order
