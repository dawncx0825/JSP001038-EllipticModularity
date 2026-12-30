import SiegelCompact

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open Filter Topology

def strict (C t : ℝ) (x : Gi K) :=
  ∀ v : InfinitePlace K, (∀ j, ‖evalArch v x 0 j‖ < C) ∧
    (∀ i j, ‖evalArch v x⁻¹ i j‖ < C) ∧ ‖shear (evalArch v x)‖ < C ∧
    ‖(evalArch v x).det‖ < C*t ∧ t < C*‖(evalArch v x).det‖

theorem strict_open (C t : ℝ) : IsOpen {x : Gi K | strict C t x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, strict C t y
  apply eventually_all.mpr
  intro v
  have e := eval_cont v
  have a := e.matrix_det.norm
  obtain ⟨h,i,j,k,l⟩ := hx v
  refine (eventually_all.mpr (fun q => ?_)).and
    ((eventually_all.mpr (fun r => eventually_all.mpr (fun q => ?_))).and
      (((shear_cont v).norm.continuousAt.eventually (gt_mem_nhds j)).and ?_))
  · exact ((e.matrix_elem 0 q).norm.continuousAt.eventually (gt_mem_nhds (h q)))
  · exact (((e.comp continuous_inv).matrix_elem r q).norm.continuousAt.eventually
      (gt_mem_nhds (i r q)))
  · exact (a.continuousAt.eventually (gt_mem_nhds k)).and
      ((continuous_const.mul a).continuousAt.eventually (lt_mem_nhds l))

omit [NumberField K] in
theorem widen {C t : ℝ} {x : Gi K} (p : 0 < t) (a : shape C x) (b : balanced C t x) :
    strict (C+1) t x := by
  intro v
  obtain ⟨h,i,j⟩ := a v
  obtain ⟨k,l⟩ := b v
  have n := norm_pos_iff.mpr (eval_det v x)
  exact ⟨fun q => (h q).trans_lt (by linarith),fun r q => (i r q).trans_lt (by linarith),
    j.trans_lt (by linarith),by nlinarith,by nlinarith⟩

omit [NumberField K] in
theorem weak {C t : ℝ} {x : Gi K} (h : strict C t x) : shape C x ∧ balanced C t x :=
  ⟨fun v => ⟨fun j => ((h v).1 j).le,fun i j => ((h v).2.1 i j).le,(h v).2.2.1.le⟩,
    fun v => ⟨(h v).2.2.2.1.le,(h v).2.2.2.2.le⟩⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.strict_open
#print axioms JSP1038.Siegel.widen
#print axioms JSP1038.Siegel.weak
