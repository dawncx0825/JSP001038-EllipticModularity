import HeightBox

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


open InfinitePlace.Completion MulOpposite

omit [NumberField K] in
theorem compact_place (v : InfinitePlace K) (B : ℝ) :
    ∃ A : Set (GL (Fin 2) v.Completion), IsCompact A ∧
      ∀ x : Gi K, (∀ i j, ‖evalArch v x i j‖ ≤ B) →
        (∀ i j, ‖evalArch v x⁻¹ i j‖ ≤ B) → x v ∈ A := by
  let P := extensionEmbedding v ⁻¹' Metric.closedBall (0 : ℂ) B
  have k : IsCompact P := (isometry_extensionEmbedding v).isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall _ _)
  let Q := {x : Matrix (Fin 2) (Fin 2) v.Completion | ∀ i j, x i j ∈ P}
  have q : IsCompact Q := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => k
  refine ⟨_,Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (q.prod (opHomeomorph.symm.isCompact_preimage.mpr q)),fun x a b => ?_⟩
  constructor
  · intro i j
    exact Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (a i j))
  · intro i j
    exact Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (b i j))

omit [NumberField K] in
theorem compact_adjust {C : ℝ} (p : 0 < C) :
    ∃ A : Set (Gi K), IsCompact A ∧ ∀ x : Gi K, shape C x →
      (adjust w (tag x) x)⁻¹ ∈ A := by
  choose A k q using fun v : InfinitePlace K => compact_place v (2*C)
  refine ⟨_,isCompact_pi_infinite k,fun x s v => ?_⟩
  let z := adjust w (tag x) x
  have a : scales (size w x)⁻¹ z := scalar_adjust w (tag x) x
  have b : scales (size w x) z⁻¹ := by
    simpa only [inv_inv] using inverse_scale (inv_pos.mpr (size_pos w x)) a
  have d : (size w x)⁻¹ ≤ 2*C := by
    simpa only [inv_inv] using! inv_anti₀ (by positivity) (size_control p s w).1
  refine q v z⁻¹ (fun i j => (column_bound _ (size_pos w x) (b v) i j).trans
    (size_control p s w).2) ?_
  rw [inv_inv]
  exact fun i j => (column_bound _ (inv_pos.mpr (size_pos w x)) (a v) i j).trans d

end JSP1038.Siegel
#print axioms JSP1038.Siegel.compact_place
#print axioms JSP1038.Siegel.compact_adjust
