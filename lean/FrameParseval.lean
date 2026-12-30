import FrameOrthogonality

noncomputable section
namespace JSP1038.Direct
open Matrix
variable {B : Type} [Fintype B] [DecidableEq B]

theorem OrthoRows.pair {A : B → B → ℂ} (h : OrthoRows A) (v w : B → ℂ) :
    ∑ i, (∑ j, A i j * v j) * star (∑ k, A i k * w k) =
    ∑ j, v j * star (w j) := by
  simp only [star_sum,star_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · have e := h.columns j j
    simp only [ite_true] at e
    calc
      _ = (∑ i, A i j * star (A i j)) * (v j * star (w j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; ring
      _ = _ := by rw [e,one_mul]
  · intro k _ n
    have e := h.columns j k
    rw [ite_eq_right (Ne.symm n)] at e
    calc
      _ = (∑ i, A i j * star (A i k)) * (v j * star (w k)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; ring
      _ = _ := by rw [e,zero_mul]

theorem OrthoRows.parseval {A : B → B → ℂ} (h : OrthoRows A) (v : B → ℂ) :
    ∑ i, ‖∑ j, A i j * v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.sq_norm,Complex.star_def,Complex.mul_conj] using h.pair v v

end JSP1038.Direct
#print axioms JSP1038.Direct.OrthoRows.parseval
