import AdjointSum

noncomputable section
namespace JSP1038.Adjoint
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2800000
variable {B : Type} [Fintype B] {n : ℕ}

variable {X : Type} (c : X → B → ℝ → X)

def D (f : X → ℂ) (x : X) (b : B) := deriv (fun r => f (c x b r)) 0

def current (f : Slots B (n+1) → X → ℂ) (p : Slots B n → X → ℂ)
    (s : Slots B (n+1)) (i : Fin (n+1)) (x : X) :=
  conj (f s x) * p (i.removeNth s) x

theorem divergence (x : X) (z : ∀ b, c x b 0 = x)
    (f : Slots B (n+1) → X → ℂ) (p : Slots B n → X → ℂ)
    (hf : ∀ s b, DifferentiableAt ℝ (fun r => f s (c x b r)) 0)
    (hp : ∀ s b, DifferentiableAt ℝ (fun r => p s (c x b r)) 0)
    (k : ∀ i s, ∑ b : B, D c (f (Function.update s i b)) x b = 0) :
    ∑ s : Slots B (n+1), conj (f s x) * (∑ i : Fin (n+1), (-1 : ℝ)^i.val •
      D c (p (i.removeNth s)) x (s i)) =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val • ∑ s : Slots B (n+1),
        D c (current f p s i) x (s i) := by
  simp only [Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  apply congrArg ((-1 : ℝ)^i.val • ·)
  have h : ∑ s : Slots B (n+1), conj (D c (f s) x (s i)) * p (i.removeNth s) (c x (s i) 0) = 0 := by
    simp only [z]
    exact sum_contract i (fun b s => D c (f s) x b) (k i) (fun t => p t x)
  have e := sum_product (fun s r => f s (c x (s i) r))
    (fun s r => p (i.removeNth s) (c x (s i) r))
    (fun s => D c (f s) x (s i)) (fun s => D c (p (i.removeNth s)) x (s i))
    (fun s => (hf s _).hasDerivAt) (fun s => (hp _ _).hasDerivAt) h
  simp only [z] at e
  exact e.symm

end JSP1038.Adjoint
#print axioms JSP1038.Adjoint.divergence
