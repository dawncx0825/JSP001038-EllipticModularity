import SiegelDet

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram
omit [NumberField K] in
theorem shear_cont (v : InfinitePlace K) :
    Continuous (fun y : Gi K => shear (evalArch v y)) := by
  have h := (eval_cont v).mul (eval_cont v).matrix_conjTranspose
  exact (h.matrix_elem 1 0).div (h.matrix_elem 0 0) (fun y => pos00 (eval_det _ _))

theorem uniform {P : Set (G K)} (k : IsCompact P) {I : Type} [Finite I]
    (f : I → Gi K → ℝ) (h : ∀ i, Continuous (f i)) :
    ∃ C : ℝ, ∀ z ∈ P, ∀ i, f i z.2 ≤ C := by
  obtain ⟨C,c⟩ := (isCompact_iUnion fun i => k.image ((h i).comp continuous_snd)).bddAbove
  exact ⟨C,fun z m i => c (Set.mem_iUnion.mpr ⟨i,z,m,rfl⟩)⟩

theorem on_compact {P : Set (G K)} (k : IsCompact P) (b : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ b ≤ C ∧ ∀ z ∈ P, shape C z.2 ∧ balanced C 1 z.2 := by
  obtain ⟨A,a⟩ := uniform k (fun i : InfinitePlace K × Fin 2 =>
    fun x => ‖evalArch i.1 x 0 i.2‖) (fun i => ((eval_cont _).matrix_elem _ _).norm)
  obtain ⟨B,d⟩ := uniform k (fun i : InfinitePlace K × Fin 2 × Fin 2 =>
    fun x => ‖evalArch i.1 x⁻¹ i.2.1 i.2.2‖) (fun i =>
      (((eval_cont _).comp continuous_inv).matrix_elem _ _).norm)
  obtain ⟨F,f⟩ := uniform k (fun v x => ‖shear (evalArch v x)‖) (fun v => (shear_cont v).norm)
  obtain ⟨D,m⟩ := uniform k (fun v x => ‖(evalArch v x).det‖) (fun v => (eval_cont v).matrix_det.norm)
  obtain ⟨R,r⟩ := uniform k (fun v x => ‖(evalArch v x).det‖⁻¹)
    (fun v => (eval_cont v).matrix_det.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (eval_det _ _)))
  obtain ⟨C,c⟩ := (show Set.Finite ({1,b,A,B,F,D,R} : Set ℝ) from by simp).bddAbove
  refine ⟨C,c (by simp),c (by simp),fun z hz => ⟨fun v => ?_,fun v => ?_⟩⟩
  · exact ⟨fun j => (a z hz (v,j)).trans (c (by simp)),
      fun i j => (d z hz (v,i,j)).trans (c (by simp)),(f z hz v).trans (c (by simp))⟩
  · rw [mul_one,← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (eval_det _ _))]
    exact ⟨(m z hz v).trans (c (by simp)),(r z hz v).trans (c (by simp))⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.shear_cont
#print axioms JSP1038.Siegel.on_compact
