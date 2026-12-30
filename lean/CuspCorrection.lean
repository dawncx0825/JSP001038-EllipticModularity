import CuspOffset
import CuspStabilizer

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

variable (U : Level K)

theorem exists_correction :
    ∃ p : (Gf K ⧸ U.val) → ℝ, ∀ (g : Borel K) (x : Gf K),
      p ↑(finitePart g * x) = rise g + p ↑x := by
  let : MulAction (Borel K) (Gf K ⧸ U.val) := MulAction.compHom _ finitePart
  have h : ∀ (g : Borel K) (a : Gf K ⧸ U.val), g • a = a → rise g = 0 := by
    intro g a
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    intro e
    exact stable_rise (U := U) (x := x) g (QuotientGroup.eq.mp e.symm)
  obtain ⟨p,m⟩ := torsor_offset rise rise_mul h
  exact ⟨p,fun g x => m g (x : Gf K ⧸ U.val)⟩

def correction (x : Gf K) := (exists_correction U).choose ↑x

theorem correct_mul (g : Borel K) (x : Gf K) :
    correction U (finitePart g * x) = rise g + correction U x :=
  (exists_correction U).choose_spec g x

theorem correct_right (x b : Gf K) (h : b ∈ U.val) :
    correction U (x*b) = correction U x := by
  have e : (↑x : Gf K ⧸ U.val) = ↑(x*b) := QuotientGroup.eq.mpr (by simpa using h)
  exact congrArg (exists_correction U).choose e.symm

theorem correction_cont : Continuous (correction U) := by
  let : DiscreteTopology (Gf K ⧸ U.val) := QuotientGroup.discreteTopology U.property.1
  exact (continuous_of_discreteTopology (f := (exists_correction U).choose)).comp
    (QuotientGroup.continuous_mk (N := U.val))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.exists_correction
#print axioms JSP1038.Siegel.correction_cont
