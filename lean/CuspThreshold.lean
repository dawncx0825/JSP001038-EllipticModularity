import CuspPeak
import CuspSeparation
import SiegelCover

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

variable {U : Level K}

theorem Strip.threshold (S : Strip U) :
    ∃ H : ℝ, ∀ x ∈ S.D, ∀ y ∈ S.D, ∀ g : RationalGroup K, aligns U g x y →
      H < peak U x → line g 1 = 0 ∧ peak U x = peak U y := by
  obtain ⟨T,hT,r⟩ := deep_lower U S.compact S.pos
  obtain ⟨B,_,q⟩ := peak_control U S.compact S.pos
  refine ⟨Real.log T + B,?_⟩
  intro x hx y hy g h p
  obtain ⟨a,b,t,k⟩ := S.bounds x hx
  obtain ⟨a',b',_⟩ := S.bounds y hy
  have m := (abs_le.mp (q x a b t k)).2
  have l : T < t := (Real.log_lt_log_iff hT (balance_pos S.pos k)).mp (by linarith)
  have z := r g x y t l a a' b b' k h
  exact ⟨z,congrArg (· / weight K) (altitude_eq h z)⟩

def cutoff (m t : ℝ) := Real.smoothTransition (t-m) * (t-m)

theorem cutoff_zero {m t : ℝ} (p : t ≤ m) : cutoff m t = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr p),zero_mul]

theorem cutoff_full {m t : ℝ} (p : m+1 ≤ t) : cutoff m t = t-m := by
  rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

theorem cutoff_bounds (m t : ℝ) :
    0 ≤ cutoff m t ∧ cutoff m t ≤ max 0 (t-m) ∧ t - cutoff m t ≤ m+1 := by
  rcases le_or_gt t m with h|h
  · rw [cutoff_zero h]
    exact ⟨le_rfl,le_max_left _ _,by linarith⟩
  have k := sub_nonneg.mpr h.le
  have a : 0 ≤ cutoff m t := mul_nonneg (Real.smoothTransition.nonneg _) k
  refine ⟨a,(mul_le_of_le_one_left k (Real.smoothTransition.le_one _)).trans (le_max_right _ _),?_⟩
  rcases le_or_gt (m+1) t with u|u
  · rw [cutoff_full u]; linarith
  · linarith

end JSP1038.Siegel
#print axioms JSP1038.Siegel.Strip.threshold
#print axioms JSP1038.Siegel.cutoff_bounds
