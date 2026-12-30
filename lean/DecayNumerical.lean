import Mathlib
noncomputable section
namespace JSP1038.Decay
open Real

theorem raise_index (y d w : ℝ) (p : 0 < d) (q : 0 < w) (N : ℕ) :
    ∃ m : ℕ, 0 < m/d+y-1/2 ∧ (N : ℝ) ≤ (m/d+y-1/2)*w := by
  obtain ⟨m,h⟩ := exists_nat_gt (((N : ℝ)/w-y+1/2)*d)
  have a := (lt_div_iff₀ p).mpr h
  have k : (N : ℝ)/w < m/d+y-1/2 := by linarith
  exact ⟨m,lt_of_le_of_lt (by positivity) k,((div_lt_iff₀ q).mp k).le⟩

theorem numerical {y d w C B v t u r : ℝ} {N m : ℕ}
    (a : 0 < m/d+y-1/2) (k : (N : ℝ) ≤ (m/d+y-1/2)*w)
    (p : 0 < B) (q : 0 < C) (b : 0 < v) (s : 1 ≤ t)
    (i : w*(log t-log C) ≤ log v) (z : 0 ≤ r) (j : r ≤ C)
    (f : v^y * u ≤ B * (exp (-(log v / d))*r)^m) :
    √v * u * t^N ≤ B * C^m * exp ((m/d+y-1/2)*w*log C) := by
  let M : ℝ := m/d+y-1/2
  have t0 : 0 < t := one_pos.trans_le s
  have l : -M*log v + N*log t ≤ M*w*log C := by
    have a' := mul_le_mul_of_nonneg_left i a.le
    have k' := mul_le_mul_of_nonneg_right k (log_nonneg s)
    unfold M
    linarith
  have e : √v * u * t^N = (v^y * u) * exp ((1/2-y)*log v + N*log t) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos b,rpow_def_of_pos b,exp_add,exp_nat_mul,exp_log t0]
    rw [show (1/2-y)*log v = log v*(1/2)-log v*y by ring,exp_sub]
    field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_right f (exp_pos _).le).trans ?_
  have c := pow_le_pow_left₀ z j m
  rw [mul_pow]
  calc
    _ ≤ B * (exp (-(log v / d)) ^ m * C^m) *
        exp ((1/2-y)*log v + N*log t) := by gcongr
    _ = B * C^m * exp (-M*log v + N*log t) := by
      rw [← exp_nat_mul,show -M*log v + N*log t =
        ↑m * -(log v / d) + ((1/2-y)*log v + N*log t) by unfold M; ring,exp_add (↑m * -(log v / d))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr l) (by positivity)

end JSP1038.Decay
#print axioms JSP1038.Decay.raise_index
#print axioms JSP1038.Decay.numerical
