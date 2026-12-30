import FiberMean

noncomputable section
namespace JSP1038.Fiber
open Adelic Siegel Matrix NumberField MeasureTheory Filter Topology
open RamanujanBound.Cusp RamanujanBound.Statement
open scoped Classical MatrixGroups
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K]
variable (D : Domain 2 K) (x : G K)

def controlled (f : G K → ℂ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

variable {f : G K → ℂ}

theorem integrable (h : controlled f) : Integrable (fun u => f (sample D x u)) D.measure := by
  obtain ⟨c,C,k⟩ := h
  exact (integrable_const C).mono' (c.comp (sample_cont D x)).aestronglyMeasurable
    (Eventually.of_forall fun u => k _)

theorem mean_zero (l : Left f) (h : controlled f) (p : ∀ y, 0 ≤ (f y).re)
    (r : ∀ y, (f y).im = 0) (z : mean D x f = 0) : f x = 0 := by
  have a := integrable D x h
  have t : ∫ u, (f (sample D x u)).re ∂D.measure = 0 := by
    exact (integral_re a).trans (congrArg Complex.re z)
  have e := (integral_eq_zero_iff_of_nonneg (fun u => p (sample D x u)) a.re).mp t
  apply at_point D x l h.1
  filter_upwards [e] with u hu
  exact Complex.ext hu (r _)

theorem mean_flow (l : Left f) (h : controlled f) (b : ℝ → G K)
    (e : b 0 = 1) (s : ∀ t, Special (b t)) (a : ∀ t u, b (t+u) = b t * b u)
    {g : G K → ℂ} (d : ∀ y, HasDerivAt (fun t => f (y*b t)) (g y) 0)
    (k : controlled g) : mean D x g = 0 := by
  let F := fun t u => f (sample D x u * b t)
  let H := fun t u => g (sample D x u * b t)
  have q (t) : Continuous (F t) := h.1.comp ((sample_cont D x).mul_const _)
  have j : F 0 = (fun u => f (sample D x u)) := by ext; simp [F,e]
  have y : H 0 = (fun u => g (sample D x u)) := by ext; simp [H,e]
  have p (u : D.set) (t : ℝ) : HasDerivAt (fun t => F t u) (H t u) t := by
    have m := d (sample D x u * b t)
    have m' : HasDerivAt (fun r => f (sample D x u * b t * b r)) (H t u) (t-t) := by
      rw [sub_self]; exact m
    have n := m'.scomp (h := fun r => r-t) t ((hasDerivAt_id' t).sub_const t)
    have eq (r : ℝ) : b t * b (r-t) = b r := by rw [← a,add_sub_cancel]
    simpa only [Function.comp_def,F,one_smul,mul_one,mul_assoc,eq] using n
  obtain ⟨C,m⟩ := k.2
  have v := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := D.measure) (F := F) (F' := H) (x₀ := 0) (bound := fun _ => C)
    Filter.univ_mem (Eventually.of_forall fun t => (q t).aestronglyMeasurable)
    (by rw [j]; exact integrable D x h)
    (by rw [y]; exact (integrable D x k).aestronglyMeasurable)
    (Eventually.of_forall fun u t _ => m _) (integrable_const _)
    (Eventually.of_forall fun u t _ => p u t)
  have r : (fun t => ∫ u, F t u ∂D.measure) = fun _ => mean D x f :=
    funext fun t => translate D x (s t) l
  have n := v.2
  rw [r,y] at n
  exact n.unique (hasDerivAt_const _ _)

end JSP1038.Fiber
#print axioms JSP1038.Fiber.integrable
#print axioms JSP1038.Fiber.mean_zero
#print axioms JSP1038.Fiber.mean_flow
