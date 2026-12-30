import SiegelReduction
import JSP1038.ArchLift
import SiegelShear

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open RamanujanBound.Cusp GaussianFoundations.Ideles

open InfinitePlace.Completion Adelic.Gram

omit [NumberField K] in
theorem shear_real (x : Gi K) (v : InfinitePlace K) (h : v.IsReal) :
    conj (shear (evalArch v x)) = shear (evalArch v x) := by
  have m (i j : Fin 2) : conj (evalArch v x i j) = evalArch v x i j := real_entry v h _
  simp [shear,form,Matrix.mul_apply,Fin.sum_univ_two,m]

theorem additive :
    ∃ (P : Set (AF K)) (B : ℝ), IsCompact P ∧ ∀ x : Gi K, ∃ a : K,
      algebraMap K (AF K) a ∈ P ∧ ∀ v : InfinitePlace K,
      ‖shear (evalArch v x) + v.embedding a‖ ≤ B := by
  obtain ⟨r,_,h⟩ := exists_domain_subset K
  have hc : IsCompact (cube K r) := isCompact_cube
  let evC (v : InfinitePlace K) (z : Adele K) := extensionEmbedding v (z.1 v)
  have k (v : InfinitePlace K) : Continuous (evC v) :=
    (isometry_extensionEmbedding v).continuous.comp ((continuous_apply v).comp continuous_fst)
  have c := isCompact_iUnion fun v : InfinitePlace K => hc.image (k v).norm
  obtain ⟨B,hB⟩ := c.bddAbove
  refine ⟨Prod.snd '' cube K r,B,hc.image continuous_snd,fun x => ?_⟩
  choose y e using fun v => exists_entry v _ (shear_real x v)
  let z : Adele K := (y,0)
  obtain ⟨a,m,_⟩ := existsUnique_add_mem_domain z
  refine ⟨a,⟨_,h m,?_⟩,fun v => ?_⟩
  · change (0 : AF K) + algebraMap K (AF K) a = _
    rw [zero_add]
  · apply hB
    refine Set.mem_iUnion.mpr ⟨v,_,h m,?_⟩
    change ‖extensionEmbedding v (y v + algebraMap K v.Completion a)‖ = _
    rw [map_add,e]
    exact congrArg (fun b => ‖shear (evalArch v x) + b‖)
      (extensionEmbedding_coe v ((WithAbs.equiv v.val).symm a))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.shear_real
#print axioms JSP1038.Siegel.additive
