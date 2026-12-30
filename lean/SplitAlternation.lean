import SlotCancellation
import Mathlib.GroupTheory.Perm.Option

noncomputable section
namespace JSP1038.Direct
open Equiv
variable {I B : Type} [Fintype I] [DecidableEq I]

def rest (s : Option I → B) (j : Option I) : I → B :=
  fun i => s (swap none j (some i))

theorem split_extra (F : B → (I → B) → ℂ) (s : Option I → B) :
    (∑ j : Option I, (Perm.sign (swap none j) : ℤ) •
      ∑ σ : Perm I, (Perm.sign σ : ℤ) • F (s j) (rest s j ∘ σ)) =
    ∑ τ : Perm (Option I), (Perm.sign τ : ℤ) • F (s (τ none)) (s ∘ τ ∘ some) := by
  rw [← Equiv.sum_comp Perm.decomposeOption.symm
    (fun τ => (Perm.sign τ : ℤ) • F (s (τ none)) (s ∘ τ ∘ some)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change _ = (Perm.sign (swap none j * σ.optionCongr) : ℤ) •
    F (s ((swap none j * σ.optionCongr) none)) (s ∘ (swap none j * σ.optionCongr) ∘ some)
  rw [map_mul,optionCongr_sign,Units.val_mul,mul_smul,Perm.mul_apply,optionCongr_apply,
    Option.map_none,swap_apply_left]
  rfl

end JSP1038.Direct
#print axioms JSP1038.Direct.split_extra
