import CentralFlow

noncomputable section
namespace JSP1038.Direct
open Matrix
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

def OrthoRows (A : B → B → ℂ) : Prop :=
  ∀ i j, ∑ k, A i k * star (A j k) = if i = j then 1 else 0

theorem OrthoRows.columns {A : B → B → ℂ} (h : OrthoRows A) (i j : B) :
    ∑ k, A k i * star (A k j) = if i = j then 1 else 0 := by
  let M : Matrix B B ℂ := Matrix.of A
  have e : M * Mᴴ = 1 := Matrix.ext fun u v => (h u v).trans (Matrix.one_apply.symm)
  have s := congrArg (fun m : Matrix B B ℂ => m j i) (mul_eq_one_comm.mp e)
  simp only [mul_apply,conjTranspose_apply,one_apply] at s
  simpa only [M,of_apply,mul_comm,eq_comm] using s

def powers (I : Type) [Fintype I] (A : B → B → ℂ) (s t : I → B) : ℂ :=
  ∏ i, A (s i) (t i)

theorem OrthoRows.powers {A : B → B → ℂ} (h : OrthoRows A) :
    OrthoRows (Direct.powers I A) := by
  intro s t
  simp only [Direct.powers,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : I) (k : B) => A (s i) k * star (A (t i) k))]
  simp only [h _ _]
  by_cases e : s = t
  · subst t; simp
  · rw [ite_eq_right e]
    obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := not_forall.mp (mt funext e)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end JSP1038.Direct
#print axioms JSP1038.Direct.OrthoRows.columns
#print axioms JSP1038.Direct.OrthoRows.powers
