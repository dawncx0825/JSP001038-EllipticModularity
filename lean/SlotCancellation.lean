import CentralFlow

/-! Alternation kills a sum of terms, each invariant under swapping
the differentiation slot with its own place. -/
noncomputable section
namespace JSP1038.Direct
open Equiv
open scoped Classical

variable {I B : Type} [Fintype I] [DecidableEq I]

theorem swap_cancel (p : I) (F : (Option I → B) → ℂ)
    (h : ∀ s, F (s ∘ swap none (some p)) = F s) (s : Option I → B) :
    ∑ σ : Perm (Option I), (Perm.sign σ : ℤ) • F (s ∘ σ) = 0 := by
  let t : Perm (Option I) := swap none (some p)
  let f := fun σ : Perm (Option I) => (Perm.sign σ : ℤ) • F (s ∘ σ)
  have a (σ : Perm (Option I)) : f (σ*t) = - f σ := by
    have u : Perm.sign t = -1 := Perm.sign_swap (by simp)
    change (Perm.sign (σ*t) : ℤ) • F ((s ∘ σ) ∘ swap none (some p)) = _
    rw [h,map_mul,u,mul_neg_one,Units.val_neg,neg_smul]
  have e : ∑ σ, f (σ*t) = ∑ σ, f σ := Equiv.sum_comp (Equiv.mulRight t) f
  simp only [a,Finset.sum_neg_distrib] at e
  change ∑ σ, f σ = 0
  exact neg_eq_self.mp e

theorem slot_cancel (place : B → I) (F : (Option I → B) → ℂ)
    (h : ∀ (s : Option I → B) (p : I),
      (if place (s (some p)) = p then F (s ∘ swap none (some p)) else 0) =
      (if place (s none) = p then F s else 0)) (s : Option I → B) :
    ∑ σ : Perm (Option I), (Perm.sign σ : ℤ) • F (s ∘ σ) = 0 := by
  let g (p : I) (v : Option I → B) := if place (v none) = p then F v else 0
  have e (v : Option I → B) : F v = ∑ p, g p v := by simp [g]
  conv_lhs => arg 2; ext σ; rw [e,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => swap_cancel p (g p) ?_ s
  intro v
  simpa only [g,Function.comp_apply,swap_apply_left] using h v p

end JSP1038.Direct
#print axioms JSP1038.Direct.slot_cancel
