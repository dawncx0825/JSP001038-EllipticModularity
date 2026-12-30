import DecayMinimum
import DecayRapid
import DecayNumerical
import CuspPeak
import ArchChart
import SiegelArch

noncomputable section
namespace JSP1038.Decay
open AutomorphicRepComparison AutomorphicRepresentationsGL NumberField
open RankinSelbergTheory (IsSmoothBoundedCuspidal)
open scoped Classical
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K]

open RankinSelbergTheory Realization.Model
open RamanujanSelberg.AdelicModelIsomorphism
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂)

open Siegel

theorem lower_bound {x : Gi K} {C t : ℝ} (p : 0 < C) (s : 1 ≤ t) (b : balanced C t x) :
    weight K * (Real.log t - Real.log C) ≤ Real.log (volume x) := by
  have h (v : InfinitePlace K) := norm_pos_iff.mpr (Adelic.eval_det v x)
  rw [weight,Finset.sum_mul,volume,Real.log_prod (fun v _ => pow_ne_zero _ (h v).ne')]
  apply Finset.sum_le_sum
  intro v _
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by
    have r := (abs_le.mp (log_det p (one_pos.trans_le s) b v)).1
    linarith) (Nat.cast_nonneg _)

def rapidOn (C : ℝ) (f : Gi K → ℂ) : Prop :=
  ∀ N : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x : Gi K, ∀ t : ℝ, 1 ≤ t → Siegel.shape C x →
    balanced C t x → ‖f x‖ * t^N ≤ B

theorem rapid_slice {ρ : AutomorphicRepresentation.Rep K 2} (c : ρ.Cuspidal)
    {φ : AutomorphicRepresentation.AdelicFunction K 2} (h : φ ∈ ρ.V) {C : ℝ} (p : 0 < C) :
    rapidOn C (fun x => scaleArch x * φ (toSlice x).val) := by
  obtain ⟨y,b⟩ := rapid_adelic ρ c
  intro N
  have l : 0 < (2 * (dK K : ℝ)) := mul_pos two_pos (Nat.cast_pos.mpr dK_pos)
  obtain ⟨m,r,q⟩ := raise_index y _ _ l (weight_pos (K := K)) N
  obtain ⟨B,j,z⟩ := b φ h m
  refine ⟨B*C^m * Real.exp (((m : ℝ)/(2*dK K)+y-1/2)*weight K*Real.log C),
    by positivity,fun x t s a g => ?_⟩
  rw [norm_mul,scale_eq,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply numerical r q j p (volume_pos x) s (lower_bound p s g) (mv_nonneg _) (row_bound p a)
  have u := z (toSlice x).val
  change ‖(ad (model x) : ℂ) ^ (y : ℂ) * φ (toSlice x).val‖ ≤
    B * (Real.exp (-tG (model x)) * mv (model x))^m at u
  rwa [norm_mul,Complex.norm_cpow_real,volume_eq,time_eq,Complex.norm_real,
    Real.norm_of_nonneg (volume_pos x).le] at u

end JSP1038.Decay
#print axioms JSP1038.Decay.lower_bound
#print axioms JSP1038.Decay.rapid_slice
