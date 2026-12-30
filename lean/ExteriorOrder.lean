import SplitAlternation
import Mathlib

noncomputable section
namespace JSP1038.Direct
open Equiv
variable {n : ℕ} {I B : Type} [Fintype I] [DecidableEq I]

def slotEquiv (e : I ≃ Fin n) : Option I ≃ Fin (n+1) :=
  e.optionCongr.trans (finSuccEquiv n).symm

omit [Fintype I] [DecidableEq I] in
theorem slot_some (e : I ≃ Fin n) (i : I) :
    slotEquiv e (some i) = (e i).succ := by
  simp [slotEquiv]

omit [Fintype I] [DecidableEq I] in
theorem slot_none (e : I ≃ Fin n) : slotEquiv e none = 0 := by
  simp [slotEquiv]

omit [Fintype I] in
theorem slot_rest (e : I ≃ Fin n) (s : Fin (n+1) → B) (j : I) :
    rest (s ∘ slotEquiv e) (some j) =
      ((e j).succ.removeNth s ∘ (e j).cycleRange) ∘ e := by
  funext i
  change s (slotEquiv e (swap none (some j) (some i))) =
    s ((e j).succ.succAbove ((e j).cycleRange (e i)))
  rw [Fin.succAbove_cycleRange]
  by_cases h : i = j
  · subst i; rw [swap_apply_right,swap_apply_right,slot_none]
  · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using h),slot_some,
      swap_apply_of_ne_of_ne (by simp) (by simpa using h)]

theorem exterior_order (e : I ≃ Fin n) (F : B → (Fin n → B) → ℂ)
    (h : ∀ b v (σ : Perm (Fin n)), F b (v ∘ σ) = (Perm.sign σ : ℤ) • F b v)
    (s : Fin (n+1) → B) :
    (∑ j : Option I, (Perm.sign (swap none j) : ℤ) •
      F ((s ∘ slotEquiv e) j) (rest (s ∘ slotEquiv e) j ∘ e.symm)) =
    ∑ j : Fin (n+1), (-1 : ℝ) ^ j.val • F (s j) (j.removeNth s) := by
  rw [Fintype.sum_option,Fin.sum_univ_succ]
  congr 1
  · have a : rest (s ∘ slotEquiv e) none ∘ e.symm = (0 : Fin (n+1)).removeNth s := by
      funext i
      simp [rest,slot_some,Fin.removeNth]
    simp [a,slot_none]
  · rw [← e.sum_comp (fun j : Fin n =>
      (-1 : ℝ) ^ j.succ.val • F (s j.succ) (j.succ.removeNth s))]
    apply Finset.sum_congr rfl
    intro j _
    rw [slot_rest,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,h,
      Perm.sign_swap (by simp),Fin.sign_cycleRange]
    simp [slot_some,pow_succ,Complex.real_smul]
end JSP1038.Direct
#print axioms JSP1038.Direct.exterior_order
