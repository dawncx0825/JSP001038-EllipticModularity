import CuspThreshold
import CuspShift

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)

structure EndData (U : Level K) extends Strip U where
  H : ℝ
  deep : ∀ x ∈ D, ∀ y ∈ D, ∀ g : RationalGroup K, aligns U g x y →
    H < peak U x → line g 1 = 0 ∧ peak U x = peak U y

theorem endData (U : Level K) : Nonempty (EndData U) := by
  obtain ⟨S⟩ := exists_strip U
  obtain ⟨r,h⟩ := S.threshold
  exact ⟨S,r,h⟩

variable (S : EndData U)
def trim (n : ℕ) (x : G K) : Space w :=
  retract w (cutoff (S.H + n) (peak U x)) (position w x.2)

theorem trim_right (n : ℕ) (x b : G K) (a : b.1 ∈ U.val) (h : atInfinity b.2) :
    trim w S n (x*b) = trim w S n x := by
  simp only [trim,peak,altitude_right x b a h,Prod.snd_mul,(same_pos w x.2 b.2 h).2]

theorem trim_low (n : ℕ) (x : G K) (h : peak U x ≤ S.H + n) :
    trim w S n x = position w x.2 := by
  rw [trim,cutoff_zero h,retract_zero]

theorem trim_agrees (n : ℕ) {x y : G K} (a : x ∈ S.D) (b : y ∈ S.D)
    (g : RationalGroup K) (h : aligns U g x y) :
    trim w S n y = Triangle.act w (JSP1038.diagonal g).2 (trim w S n x) := by
  have p : position w y.2 =
      Triangle.act w (JSP1038.diagonal g).2 (position w x.2) := by
    obtain ⟨z,_,hz,e⟩ := h
    rw [act_eval,← Prod.snd_mul,e,Prod.snd_mul,(same_pos w _ _ hz).2]
  by_cases i : peak U x ≤ S.H + n
  · have j : peak U y ≤ S.H + n := by
      by_contra! j
      have k := (S.deep y b x a _ (reverse h) (by linarith)).2
      linarith
    rw [trim_low w S n x i,trim_low w S n y j,p]
  · obtain ⟨l,e⟩ := S.deep x a y b g h (by linarith)
    have f (v : InfinitePlace K) : evalArch v (JSP1038.diagonal g).2 0 1 = 0 := by
      rw [eval_entry,show g.val 0 1 = 0 from l,map_zero]
    rw [trim,trim,p,e,shift_action w _ f]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.endData
#print axioms JSP1038.Siegel.trim_right
#print axioms JSP1038.Siegel.trim_agrees
