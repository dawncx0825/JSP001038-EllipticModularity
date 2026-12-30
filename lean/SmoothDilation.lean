import FlowCoordinates

noncomputable section
namespace JSP1038.Direct
open Matrix NumberField InfinitePlace.Completion Realization.Model AutomorphicRepresentation Tangent
open scoped Classical ContDiff
set_option maxHeartbeats 520000
variable {K : Type} [Field K] [NumberField K]

-- Match the two subtype Fintypes in gln SmFin.smooth. Other gln imports
-- also register RP and CP instances with a different enumeration term.
local instance : Fintype {w : InfinitePlace K // w.IsReal} := @Subtype.fintype (InfinitePlace K)
  InfinitePlace.IsReal (fun _ => Classical.propDecidable _) (@InfinitePlace.fintype K _ _)
local instance : Fintype {w : InfinitePlace K // w.IsComplex} := @Subtype.fintype (InfinitePlace K)
  InfinitePlace.IsComplex (fun _ => Classical.propDecidable _) (@InfinitePlace.fintype K _ _)

theorem differentiate_mixed (F : ℝ → Mixed K)
    (hr : ∀ (i j : Fin 2) (v : Rv K), Differentiable ℝ
      (fun t => (F t i j).1 v))
    (hc : ∀ (i j : Fin 2) (v : Cv K), Differentiable ℝ
      (fun t => (F t i j).2 v)) : Differentiable ℝ F := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  have a : Differentiable ℝ (fun t => (F t i j).1) := differentiable_pi.mpr (hr i j)
  have b : Differentiable ℝ (fun t => (F t i j).2) := differentiable_pi.mpr (hc i j)
  exact a.prodMk b

theorem differentiate_regular (Φ : Mixed K → ℂ) (hΦ : ContDiffOn ℝ ∞ Φ (Regular K))
    (F : ℝ → Mixed K) (p : Differentiable ℝ F) (mem : ∀ t, F t ∈ Regular K) :
    Differentiable ℝ (Φ ∘ F) := by
  have hD : DifferentiableOn ℝ Φ (Regular K) := hΦ.differentiableOn (by simp)
  exact differentiableOn_univ.mp (hD.comp p.differentiableOn (fun t _ => mem t))

theorem mixed_entry (x : Gi K) (i j : Fin 2) :
    (mixedGL x).val i j =
    (fun v : Rv K => extensionEmbeddingOfIsReal v.property ((x v.val).val i j),
      fun v : Cv K => extensionEmbedding v.val ((x v.val).val i j)) :=
  InfiniteAdeleRing.ringEquiv_mixedSpace_apply K (fun v => (x v).val i j)

def pathChart (z : Gi K) : Mixed K := (mixedGL z).val

theorem chart_regular (z : Gi K) : pathChart z ∈ Regular K := mixed_regular z

theorem chart_eval {φ : AdelicFunction K 2} (g : GA K) (Φ : Mixed K → ℂ)
    (e : ∀ h : GL (Fin 2) (InfiniteAdeleSpace K), φ (g * jArch h) = Φ h.val)
    (x : Gi K) : φ (g * (toSlice x).val) = Φ (pathChart x) := by
  have q := e (mixedGL x)
  rw [j_mixed] at q
  exact q

theorem chart_smooth {φ : AdelicFunction K 2} (a : IsAut φ) (g : GA K)
    (x : ℝ → Gi K) (p : Differentiable ℝ (pathChart ∘ x)) :
    Differentiable ℝ (fun t => φ (g * (toSlice (x t)).val)) := by
  obtain ⟨Φ,hΦ,e⟩ := a.smooth g
  have d := differentiate_regular (K := K) Φ hΦ (pathChart ∘ x) p (fun t => chart_regular (x t))
  have h : (fun t => φ (g * (toSlice (x t)).val)) = Φ ∘ (pathChart ∘ x) :=
    funext fun t => chart_eval g Φ e (x t)
  rw [h]
  exact d

theorem along {φ : AdelicFunction K 2} (a : IsAut φ) (g : GA K) (x : ℝ → Gi K)
    (hr : ∀ (i j : Fin 2) (v : Rv K), Differentiable ℝ
      (fun t => extensionEmbeddingOfIsReal v.property ((x t v.val).val i j)))
    (hc : ∀ (i j : Fin 2) (v : Cv K), Differentiable ℝ
      (fun t => extensionEmbedding v.val ((x t v.val).val i j))) :
    Differentiable ℝ (fun t => φ (g * (toSlice (x t)).val)) := by
  refine chart_smooth a g x ?_
  let F := pathChart ∘ x
  apply differentiate_mixed F
  · intro i j v
    have e : (fun t => (F t i j).1 v) = (fun t =>
        extensionEmbeddingOfIsReal v.property ((x t v.val).val i j)) :=
      funext fun t => congrArg (fun a => a.1 v) (mixed_entry (x t) i j)
    rw [e]
    exact hr i j v
  · intro i j v
    have e : (fun t => (F t i j).2 v) =
        (fun t => extensionEmbedding v.val ((x t v.val).val i j)) :=
      funext fun t => congrArg (fun a => a.2 v) (mixed_entry (x t) i j)
    rw [e]
    exact hc i j v

theorem path_real {φ : AdelicFunction K 2} (a : IsAut φ) (g : GA K) (w : Rv K) :
    Differentiable ℝ (fun t => φ (g * (toSlice (pathR w t)).val)) := by
  apply along a
  · intro i j v
    by_cases h : v = w
    · subst v
      have eq (t : ℝ) : extensionEmbeddingOfIsReal w.property ((pathR w t w.val).val i j) =
          (flow ℝ t).val i j := by
        rw [pathR,singlePlace,Function.update_self]
        exact (ringEquivRealOfIsReal w.property).apply_symm_apply _
      simp only [eq,flow_val real_law,diagonal_apply]
      by_cases e : i = j <;> simp [e]
    · have n : v.val ≠ w.val := fun e => h (Subtype.ext e)
      simp only [pathR,singlePlace,Function.update_of_ne n]
      exact differentiable_const _
  · intro i j v
    simp only [pathR,singlePlace,Function.update_of_ne (real_complex_ne w v).symm]
    exact differentiable_const _

theorem path_complex {φ : AdelicFunction K 2} (a : IsAut φ) (g : GA K) (w : Cv K) :
    Differentiable ℝ (fun t => φ (g * (toSlice (pathC w t)).val)) := by
  apply along a
  · intro i j v
    simp only [pathC,singlePlace,Function.update_of_ne (real_complex_ne v w)]
    exact differentiable_const _
  · intro i j v
    by_cases h : v = w
    · subst v
      have eq (t : ℝ) : extensionEmbedding w.val ((pathC w t w.val).val i j) =
          (flow ℂ t).val i j := by
        rw [pathC,singlePlace,Function.update_self]
        exact (ringEquivComplexOfIsComplex w.property).apply_symm_apply _
      simp only [eq,flow_val complex_law,diagonal_apply]
      by_cases e : i = j <;> simp [e]
      fun_prop
    · have n : v.val ≠ w.val := fun e => h (Subtype.ext e)
      simp only [pathC,singlePlace,Function.update_of_ne n]
      exact differentiable_const _

end JSP1038.Direct
#print axioms JSP1038.Direct.path_real
#print axioms JSP1038.Direct.path_complex
