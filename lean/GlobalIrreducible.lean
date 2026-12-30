import ProductMap
import RestrictedSimple

noncomputable section
namespace JSP1038.Realization.Model
open RamanujanSelberg AutomorphicRepresentation LocalCorrespondence
open FiniteTensor Filter Topology
open scoped TensorProduct
set_option maxHeartbeats 4200000
variable {K : Type} [Field K] [NumberField K]
variable {r : Rec} {π : Rep K 2} {ψ : Fam K 2} (M : Model r π ψ)

theorem nontrivial_fin : Nontrivial (M.fin : Type) := by
  by_contra! h
  have e : M.realize = 0 := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,a,b]
    | tmul y x =>
      rw [show x = 0 from Subsingleton.elim _ _,TensorProduct.tmul_zero,map_zero,map_zero]
  have ne : π.V ≠ ⊥ := ne_bot_of_gt π.irr.2.2.1
  apply ne
  rw [← M.range,e,LinearMap.range_zero]

theorem global_irred : M.factors.twisted.action.IsIrreducible :=
  M.factors.twisted.irreducible
    (fun v => (LocalParameter.halfTwist (M.c.fin v)).irr) M.nontrivial_fin

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.global_irred
