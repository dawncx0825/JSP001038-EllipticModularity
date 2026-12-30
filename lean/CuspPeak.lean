import CuspBoundsLog
import CuspAltitude

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

def weight (K : Type) [Field K] [NumberField K] := ∑ v : InfinitePlace K, (v.mult : ℝ)

theorem weight_pos : 0 < weight K :=
  Finset.sum_pos (fun _ _ => Nat.cast_pos.mpr InfinitePlace.mult_pos) Finset.univ_nonempty

def peak (U : Level K) (x : G K) := altitude U x / weight K

variable {U : Level K} {P : Set (Gf K)} {C : ℝ}

theorem balance_pos {x : Gi K} {t : ℝ} (c : 0 < C) (k : balanced C t x) : 0 < t := by
  let v : InfinitePlace K := Classical.arbitrary _
  exact pos_of_mul_pos_right ((norm_pos_iff.mpr (eval_det v x)).trans_le (k v).1) c.le

theorem peak_control (U : Level K) (hp : IsCompact P) (c : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : G K, x.1 ∈ P → shape C x.2 →
      ∀ t, balanced C t x.2 → |peak U x - Real.log t| ≤ B := by
  obtain ⟨R,h⟩ := hp.exists_bound_of_continuousOn (correction_cont U).continuousOn
  let L := Real.log C + 2*Real.log (2*C)
  let A := weight K * L + R
  have p : 0 < weight K := weight_pos
  refine ⟨|A| / weight K + 1,by positivity,?_⟩
  intro x hx s t k
  have q := balance_pos c k
  have j : |altitude U x - Real.log t * weight K| ≤ A := by
    rw [altitude,sub_right_comm,mul_comm (Real.log t),weight,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply (abs_sub _ _).trans
    refine add_le_add ?_ (h _ hx)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [weight,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v _
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (rootLog_bound c q s k v) (Nat.cast_nonneg _)
  rw [peak,div_sub' p.ne',mul_comm (weight K),abs_div,abs_of_pos p]
  exact (div_le_div_of_nonneg_right (j.trans (le_abs_self _)) p.le).trans
    (le_add_of_nonneg_right zero_le_one)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.balance_pos
#print axioms JSP1038.Siegel.peak_control
