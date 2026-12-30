import Detection
import Probe

/-! Assemble the archimedean test from the local compact restrictions. -/
noncomputable section
namespace JSP1038.Realization.Model
open AutomorphicRepresentation LocalCorrespondence
open Adelic Adelic.Sections FiniteTensor
open scoped TensorProduct
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K]
variable {r : Rec} {π : Rep K 2} {ψ : Fam K 2} (M : Model r π ψ)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

abbrev infinity (p : Rv K ⊕ Cv K) := M.fiber (.inr p)

variable {A : ArchComplex K}
structure CompactRestriction (o : Origin A M.bottomAction (bottomDegree K)) where
  maps : Probe.Local M.infinity
  read : ∀ z : GA K, proj z = 1 → (A.X (bottomDegree K) : Type) →ₗ[ℂ] ℂ
  pure : ∀ (w : W K) (x : M.fin) z hz,
    read z hz (o.ev (w ⊗ₜ[ℂ] x)) = M.realize (maps.globalMap w ⊗ₜ[ℂ] x) z

variable {o : Origin A M.bottomAction (bottomDegree K)}
def coefficient (d : M.CompactRestriction o) : M.Coefficient o where
  probe := d.maps.globalMap
  inj := d.maps.global_inj
  read := d.read
  value v z hz := by
    induction v using TensorProduct.inductionOn with
    | add x y a b =>
      erw [map_add,map_add,map_add,map_add,Pi.add_apply,a,b]
    | tmul w x =>
      erw [TensorProduct.map_tmul]
      exact d.pure w x z hz

theorem of_compact (d : M.CompactRestriction o)
    (P : ∀ L, (actualTower (maximal K)).good L → Bounds L o) :
    Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds M.factors.twisted.action (totalAction K) :=
  M.embeds (M.coefficient d) P

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.coefficient
#print axioms JSP1038.Realization.Model.of_compact
