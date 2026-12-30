import SmoothEvaluation

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Filter Topology
open scoped ContDiff Classical
set_option maxHeartbeats 1700000
variable {K : Type} [Field K] [NumberField K]

def germ (f : Gi K → ℂ) : Prop :=
  ∀ x, ∃ h, SmoothScalar h ∧ ∀ᶠ y in 𝓝 x, h y = f y

theorem germ_of_smooth {f : Gi K → ℂ} (h : SmoothScalar f) : germ f :=
  fun _ => ⟨f,h,Eventually.of_forall fun _ => rfl⟩

theorem germ_mul {f g : Gi K → ℂ} (a : germ f) (b : germ g) : germ (f*g) := by
  intro x
  obtain ⟨u,⟨F,p,e⟩,hu⟩ := a x
  obtain ⟨v,⟨G,q,d⟩,hv⟩ := b x
  refine ⟨u*v,⟨F*G,p.mul q,fun z => congrArg₂ (· * ·) (e z) (d z)⟩,?_⟩
  filter_upwards [hu,hv] with y hy hz
  exact congrArg₂ (· * ·) hy hz

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.germ_mul
#print axioms JSP1038.Direct.Directions.germ_of_smooth
