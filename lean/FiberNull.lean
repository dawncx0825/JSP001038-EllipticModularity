import FiberIntegral

noncomputable section
namespace JSP1038.Fiber
open Adelic Siegel Matrix NumberField MeasureTheory Filter Topology
open RamanujanBound.Cusp RamanujanBound.Statement
open scoped Classical MatrixGroups
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K]
variable (D : Domain 2 K) (x : G K)

def Null (f : G K → ℂ) : Prop :=
  Integrable (fun u => f (sample D x u)) D.measure ∧ mean D x f = 0

variable {D x}
theorem Null.sum {I : Type} [Fintype I] {f : I → G K → ℂ}
    (p : ∀ i, Null D x (f i)) : Null D x (∑ i, f i) := by
  simp only [Null,mean,Finset.sum_apply]
  constructor
  · exact integrable_finsetSum _ fun i _ => (p i).1
  · rw [integral_finsetSum _ (fun i _ => (p i).1)]
    exact Finset.sum_eq_zero fun i _ => (p i).2

theorem Null.smul {f : G K → ℂ} (p : Null D x f) (c : ℝ) :
    Null D x (c • f) := by
  refine ⟨p.1.smul c,?_⟩
  simp only [mean,Pi.smul_apply,integral_smul]
  exact (congrArg (c • ·) p.2).trans (smul_zero _)

theorem Null.limit {f : ℕ → G K → ℂ} {g : G K → ℂ}
    (p : ∀ i, Null D x (f i)) (q : ∀ y, Tendsto (fun i => f i y) atTop (𝓝 (g y)))
    (b : ∃ C : ℝ, ∀ i y, ‖f i y‖ ≤ C) : mean D x g = 0 := by
  obtain ⟨C,h⟩ := b
  have e := tendsto_integral_of_dominated_convergence (μ := D.measure)
    (F := fun i u => f i (sample D x u)) (f := fun u => g (sample D x u))
    (fun _ => C) (fun i => (p i).1.aestronglyMeasurable) (integrable_const C)
    (fun i => Eventually.of_forall fun _ => h i _)
    (Eventually.of_forall fun _ => q _)
  exact tendsto_nhds_unique e (tendsto_const_nhds.congr fun i => (p i).2.symm)

end JSP1038.Fiber
#print axioms JSP1038.Fiber.Null.sum
#print axioms JSP1038.Fiber.Null.smul
#print axioms JSP1038.Fiber.Null.limit
