import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
/- Exterior sign computations from constantterm/gln 9924a353, anonymous authors,
Apache 2.0, GLN-LICENSE. EulerPoincareKernels/Defs.lean lines 189–241 and 267–337.
Local namespace and matrix definition. -/
noncomputable section
namespace JSP1038.Exterior
open Matrix
variable {ι : Type} [Fintype ι] [LinearOrder ι] {R : Type} [CommRing R]
set_option linter.unusedSectionVars false
def eps (R : Type) [CommRing R] (i : ι) : Matrix (Finset ι) (Finset ι) R :=
  Matrix.of fun S T => if i ∉ T ∧ S = insert i T then (-1) ^ (T.filter (· < i)).card else 0

theorem eps_apply (i : ι) (S T : Finset ι) : eps R i S T =
    if i ∉ T ∧ S = insert i T then (-1) ^ (T.filter (· < i)).card else 0 := rfl

theorem neg_one_pow_card_filter_lt_insert {i j : ι} {T : Finset ι} (hj : j ∉ T) : ((-1 : R) ^ ((insert j T).filter (· < i)).card) =
    (if j < i then -1 else 1) * (-1) ^ (T.filter (· < i)).card := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_comm]
  · rw [one_mul]

theorem filter_lt_erase_self {i : ι} {S : Finset ι} : (S.erase i).filter (· < i) = S.filter (· < i) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨ne_of_lt h', h⟩, h'⟩

theorem eps_mul_apply (i : ι) (M : Matrix (Finset ι) (Finset ι) R) (S T : Finset ι) :
    (eps R i * M) S T = if i ∈ S then (-1) ^ (S.filter (· < i)).card * M (S.erase i) T else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (S.erase i)]
    · rw [eps_apply, ite_eq_left ⟨Finset.notMem_erase i S, (Finset.insert_erase h).symm⟩, filter_lt_erase_self]
    · intro U _ hU; rw [eps_apply, ite_eq_right, zero_mul]; rintro ⟨h1, rfl⟩; exact hU (Finset.erase_insert h1).symm
    · simp
  · apply Finset.sum_eq_zero; intro U _; rw [eps_apply, ite_eq_right, zero_mul]
    rintro ⟨_, rfl⟩; exact h (Finset.mem_insert_self _ _)

theorem mul_eps_apply (M : Matrix (Finset ι) (Finset ι) R) (i : ι) (S T : Finset ι) :
    (M * eps R i) S T = if i ∉ T then M S (insert i T) * (-1) ^ (T.filter (· < i)).card else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ T
  · rw [ite_eq_right (not_not.2 h)]
    apply Finset.sum_eq_zero; intro U _; rw [eps_apply, ite_eq_right, mul_zero]; rintro ⟨h1, _⟩; exact h1 h
  · rw [ite_eq_left h, Finset.sum_eq_single (insert i T)]
    · rw [eps_apply, ite_eq_left ⟨h, rfl⟩]
    · intro U _ hU; rw [eps_apply, ite_eq_right, mul_zero]; rintro ⟨_, rfl⟩; exact hU rfl
    · simp

theorem eps_transpose_mul_apply (i : ι) (M : Matrix (Finset ι) (Finset ι) R) (S T : Finset ι) :
    ((eps R i)ᵀ * M) S T = if i ∉ S then (-1) ^ (S.filter (· < i)).card * M (insert i S) T else 0 := by
  rw [← transpose_apply ((eps R i)ᵀ * M), transpose_mul, transpose_transpose, mul_eps_apply]
  simp only [transpose_apply, mul_comm]

theorem mul_eps_transpose_apply (M : Matrix (Finset ι) (Finset ι) R) (i : ι) (S T : Finset ι) :
    (M * (eps R i)ᵀ) S T = if i ∈ T then M S (T.erase i) * (-1) ^ (T.filter (· < i)).card else 0 := by
  rw [← transpose_apply (M * (eps R i)ᵀ), transpose_mul, transpose_transpose, eps_mul_apply]
  simp only [transpose_apply, mul_comm]

theorem eps_deg (i : ι) (P Q : Finset ι) (h : eps R i P Q ≠ 0) : P.card = Q.card + 1 := by
  rw [eps_apply] at h
  split_ifs at h with h1
  · rw [h1.2, Finset.card_insert_of_notMem h1.1]
  · exact absurd rfl h

theorem eps_eps' (i j : ι) : eps R i * eps R j + eps R j * eps R i = 0 := by
  ext S T
  rw [Matrix.add_apply, mul_eps_apply, mul_eps_apply, eps_apply, eps_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; simp
  by_cases hi : i ∈ T
  · simp [hi, Finset.mem_insert_of_mem hi]
  by_cases hj : j ∈ T
  · simp [hj, Finset.mem_insert_of_mem hj]
  have e : insert j (insert i T) = insert i (insert j T) := Finset.insert_comm _ _ _
  simp only [hi, hj, not_false_eq_true, ite_true, Finset.mem_insert, hij, Ne.symm hij, or_self, e, true_and]
  split_ifs with hS
  · rw [neg_one_pow_card_filter_lt_insert hj, neg_one_pow_card_filter_lt_insert hi]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, not_lt.2 h.le]; ring
    · simp [h, not_lt.2 h.le]; ring
  · simp

theorem eps_sq' (i : ι) : eps R i * eps R i = 0 := by
  ext S T; rw [mul_eps_apply, eps_apply]; simp

theorem eps_iota' (i j : ι) : eps R i * (eps R j)ᵀ + (eps R j)ᵀ * eps R i = if i = j then 1 else 0 := by
  ext S T
  rw [Matrix.add_apply, eps_mul_apply, eps_transpose_mul_apply, transpose_apply, eps_apply, eps_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hi : i ∈ S
    · simp [hi, Finset.insert_erase hi, filter_lt_erase_self]
      by_cases h : T = S
      · subst h; simp [← mul_pow]
      · simp [h, Ne.symm h]
    · simp [hi]
      by_cases h : T = S
      · subst h; simp [hi, ← mul_pow]
      · rw [ite_eq_right, one_apply_ne (Ne.symm h)]; rintro ⟨h1, h2⟩; apply h
        have := congrArg (·.erase i) h2
        simp only [Finset.erase_insert hi, Finset.erase_insert h1] at this; exact this.symm
  · rw [ite_eq_right hij, Matrix.zero_apply]
    by_cases hj : j ∈ S
    · simp [hj, Finset.mem_erase, Ne.symm hij]
    by_cases hi : i ∈ S
    · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have key : (i ∉ T ∧ insert j S = insert i T) ↔ T = insert j (S.erase i) := by
        constructor
        · rintro ⟨h1, h2⟩
          have := congrArg (·.erase i) h2
          simp only [Finset.erase_insert h1, Finset.erase_insert_of_ne (Ne.symm hij)] at this
          exact this.symm
        · rintro rfl
          refine ⟨by simp [hij], ?_⟩
          rw [Finset.insert_comm, Finset.insert_erase hi]
      have e1 : ((-1 : R) ^ (S.filter (· < j)).card) =
          (if i < j then -1 else 1) * (-1) ^ ((S.erase i).filter (· < j)).card := by
        conv_lhs => rw [← Finset.insert_erase hi]
        exact neg_one_pow_card_filter_lt_insert (Finset.notMem_erase i S)
      simp only [hi, hj, hj', key, ite_true, not_false_eq_true, true_and]
      split_ifs with hT
      · subst hT
        rw [neg_one_pow_card_filter_lt_insert hj', filter_lt_erase_self, e1]
        rcases lt_or_gt_of_ne hij with h | h
        · simp [h, not_lt.2 h.le]; ring
        · simp [h, not_lt.2 h.le]; ring
      · simp
    · have : ¬ (i ∉ T ∧ insert j S = insert i T) := by
        rintro ⟨_, h2⟩
        have := h2 ▸ Finset.mem_insert_self i T
        rcases Finset.mem_insert.1 this with h | h
        · exact hij h
        · exact hi h
      simp [hi, hj, this]
end JSP1038.Exterior
