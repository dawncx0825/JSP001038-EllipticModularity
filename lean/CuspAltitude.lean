import CuspRoot
import CuspCorrection

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

def altitude (U : Level K) (x : G K) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult : ℝ) * rootLog (evalArch v x.2)) - correction U x.1

variable {U : Level K} {x y : G K}

theorem local_rise (g : Borel K) (z : Gi K) (v : InfinitePlace K) :
    rootLog (evalArch v ((JSP1038.diagonal g.val).2 * z)) =
      shiftVal g v + rootLog (evalArch v z) := by
  have h : evalArch v (JSP1038.diagonal g.val).2 0 1 = 0 := by
    rw [eval_entry,show g.val.val 0 1 = 0 from g.property,map_zero]
  rw [map_mul,rootLog_left _ _ (eval_det _ _) (eval_det _ _) h,eval_entry,eval_entry,
    InfinitePlace.norm_embedding_eq,InfinitePlace.norm_embedding_eq]
  rfl

theorem altitude_left (g : Borel K) (x : G K) :
    altitude U (JSP1038.diagonal g.val * x) = altitude U x := by
  rw [altitude,altitude,Prod.fst_mul,Prod.snd_mul,show (JSP1038.diagonal g.val).1 =
    finitePart g from rfl,correct_mul]
  simp only [local_rise,mul_add,Finset.sum_add_distrib,rise]
  ring

theorem altitude_right (x b : G K) (a : b.1 ∈ U.val) (h : atInfinity b.2) :
    altitude U (x*b) = altitude U x := by
  obtain ⟨r,p,s⟩ := h
  rw [altitude,altitude,Prod.fst_mul,Prod.snd_mul,correct_right U _ _ a]
  apply congrArg (· - correction U x.1)
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul,rootLog_right (evalArch v x.2) (evalArch v b.2) (eval_det v x.2) p (s v).1]

theorem altitude_eq {g : RationalGroup K} (h : aligns U g x y) (l : line g 1 = 0) :
    altitude U x = altitude U y := by
  obtain ⟨b,m,i,e⟩ := h
  have k := altitude_left (U := U) (⟨g,l⟩ : Borel K) x
  change altitude U (JSP1038.diagonal g * x) = _ at k
  rw [e,altitude_right _ _ m i] at k
  exact k.symm

end JSP1038.Siegel
#print axioms JSP1038.Siegel.altitude_left
#print axioms JSP1038.Siegel.altitude_right
#print axioms JSP1038.Siegel.altitude_eq
