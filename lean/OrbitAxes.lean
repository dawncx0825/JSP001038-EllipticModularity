import ComplexDirections
import RealLowest

/-! Uniqueness from one axis and its compact translates. -/
noncomputable section
namespace JSP1038.Direct
open Tangent Matrix
open scoped Classical
set_option maxHeartbeats 4700000
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem real_axes (A B : (Bool → ℂ) →ₗ[ℂ] V)
    (e : A (Pi.single false 1) = B (Pi.single false 1))
    (p : ∀ k : SO, A (symmetric k (Pi.single false 1)) =
      B (symmetric k (Pi.single false 1))) : A = B := by
  have q := p Probe.turn
  rw [Probe.rotated,map_add,map_add,map_smul,map_smul,map_smul,map_smul,e] at q
  have s := (smul_right_injective V (show (24/25 : ℂ) ≠ 0 by norm_num)) (add_left_cancel q)
  apply LinearMap.ext
  intro v
  have h : v = v false • (Pi.single false 1 : Bool → ℂ) + v true • (Pi.single true 1 : Bool → ℂ) := by
    funext i
    cases i <;> simp
  rw [h,map_add,map_add,map_smul,map_smul,map_smul,map_smul,e,s]

open ComplexVector in
theorem complex_axes (A B : (Option Bool → ℂ) →ₗ[ℂ] V)
    (e : A (Pi.single (some false) 1) = B (Pi.single (some false) 1))
    (p : ∀ k : SU, A (adjoint k (Pi.single (some false) 1)) =
      B (adjoint k (Pi.single (some false) 1))) : A = B := by
  let v₀ : Option Bool → ℂ := Pi.single (some false) 1
  have t : traceless v₀ = top := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v₀,traceless,top]
  have u : A (entries top) = B (entries top) := by
    rw [← t,entries_left]
    exact e
  have r (g : SU) : A (entries (g.val * top * star g.val)) =
      B (entries (g.val * top * star g.val)) := by
    rw [← t]
    exact p g
  apply LinearMap.ext
  intro v
  conv_lhs => rw [← entries_left v,directions]
  conv_rhs => rw [← entries_left v,directions]
  simp only [map_add,map_smul,u,r]

end JSP1038.Direct
#print axioms JSP1038.Direct.real_axes
#print axioms JSP1038.Direct.complex_axes
