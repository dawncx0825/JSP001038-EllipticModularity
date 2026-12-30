import Mathlib

noncomputable section
namespace JSP1038.Adjoint
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2800000
variable {B : Type} [Fintype B] {n : ℕ}

abbrev Slots (B : Type) (n : ℕ) := Fin n → B

theorem sum_contract (i : Fin (n+1)) (d : B → Slots B (n+1) → ℂ)
    (h : ∀ s, ∑ b : B, d b (Function.update s i b) = 0)
    (p : Slots B n → ℂ) :
    ∑ s : Slots B (n+1), conj (d (s i) s) * p (i.removeNth s) = 0 := by
  rw [← Equiv.sum_comp (i.insertNthEquiv (fun _ => B)),Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  change ∑ b : B, conj (d (i.insertNth (α := fun _ => B) b t i) (i.insertNth (α := fun _ => B) b t)) *
    p (i.removeNth (i.insertNth (α := fun _ => B) b t)) = 0
  by_cases k : Nonempty B
  · let s : Slots B (n+1) := i.insertNth (α := fun _ => B) k.some t
    have e : i.removeNth s = t := Fin.removeNth_insertNth _ _ _
    have u (b : B) : i.insertNth (α := fun _ => B) b t = Function.update s i b := by
      rw [← Fin.insertNth_removeNth,e]
    simp only [Fin.insertNth_apply_same,Fin.removeNth_insertNth]
    simp only [u,← Finset.sum_mul,← map_sum,h,
      map_zero,zero_mul]
  · let : IsEmpty B := not_nonempty_iff.mp k
    simp

theorem sum_product (f : Slots B (n+1) → ℝ → ℂ)
    (p : Slots B (n+1) → ℝ → ℂ)
    (df : Slots B (n+1) → ℂ) (dp : Slots B (n+1) → ℂ)
    (hf : ∀ s, HasDerivAt (f s) (df s) 0) (hp : ∀ s, HasDerivAt (p s) (dp s) 0)
    (h : ∑ s, conj (df s) * p s 0 = 0) :
    ∑ s, deriv (fun r => conj (f s r) * p s r) 0 =
      ∑ s, conj (f s 0) * dp s := by
  have e (s) : deriv (fun r => conj (f s r) * p s r) 0 =
      conj (df s) * p s 0 + conj (f s 0) * dp s := ((hf s).star.mul (hp s)).deriv
  simp only [e,Finset.sum_add_distrib,h,zero_add]

end JSP1038.Adjoint
#print axioms JSP1038.Adjoint.sum_contract
#print axioms JSP1038.Adjoint.sum_product
