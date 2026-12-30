import HeightBox

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


variable (S : EndData U) (y : Gf K)

theorem peak_near :
    ∃ B : ℝ, 0 < B ∧ ∀ x t, inside S y x t → |peak U (y,x) - Real.log t| ≤ B := by
  obtain ⟨B,p,q⟩ := peak_control U (isCompact_singleton (x := y)) (enlarged_pos S.pos)
  exact ⟨B,p,fun x t h => q (y,x) rfl h.2.2.1 t h.2.2.2⟩

def depth (n : ℕ) (x : Gi K) (t : ℝ) :=
  max 0 (Real.log t - cutoff (S.H+n) (peak U (y,x)))

theorem clipped_depth :
    ∃ B : ℝ, 0 < B ∧ ∀ n x t, inside S y x t →
      depth S y n x t ≤ B+n ∧ |cutoff (S.H+n) (peak U (y,x)) +
        depth S y n x t - Real.log t| ≤ B := by
  obtain ⟨R,p,k⟩ := peak_near S y
  refine ⟨R+|S.H|+1,by positivity,fun n x t h => ?_⟩
  have a := abs_le.mp (k x t h)
  have b := cutoff_bounds (S.H+n) (peak U (y,x))
  have j : 0 ≤ Real.log t := Real.log_nonneg h.2.1
  have l := le_abs_self S.H
  have m := neg_le_abs S.H
  have f : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  unfold depth
  constructor
  · exact max_le (by positivity) (by linarith)
  · rw [abs_le]
    rcases max_choice 0 (Real.log t - cutoff (S.H+n) (peak U (y,x))) with e | e
    · have d := le_max_right 0 (Real.log t - cutoff (S.H+n) (peak U (y,x)))
      rw [e] at d ⊢
      exact ⟨by linarith,by
        rcases le_max_iff.mp b.2.1 with k|k <;> linarith⟩
    · rw [e]
      constructor <;> linarith

omit [NumberField K] in
theorem retract_add (r t : ℝ) (s : Space w) :
    retract w r (retract w t s) = retract w (t+r) s := by
  simp [retract,sub_add_eq_sub_sub]


local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

theorem clip_box :
    ∃ A : Set (Space w), IsCompact A ∧ ∀ n x t, inside S y x t →
      retract w (depth S y n x t) (clipAt w S n y (tag x) (position w x)) ∈ A := by
  obtain ⟨A,k,q⟩ := position_box w (enlarged_pos S.pos)
  obtain ⟨B,_,p⟩ := clipped_depth S y
  refine ⟨_, (isCompact_Icc (a := -B) (b := B) |>.prod k).image
    (retract_smooth w).continuous,fun n x t h => ?_⟩
  refine ⟨(_,retract w (Real.log t) (position w x)),⟨abs_le.mp (p n x t h).2,
    q _ h.2.2.1 t h.2.1 h.2.2.2⟩,?_⟩
  have a := clipAt_pos w S n (y,x)
  rw [clip_eq w S n h.1] at a
  change clipAt w S n y (tag x) (position w x) = trim w S n (y,x) at a
  rw [a]
  simp only [trim,retract_add]
  congr 1
  ring

theorem clip_fixed (n : ℕ) :
    ∃ A : Set (Space w), IsCompact A ∧ ∀ x t, inside S y x t →
      clipAt w S n y (tag x) (position w x) ∈ A := by
  obtain ⟨A,k,q⟩ := clip_box w S y
  obtain ⟨B,_,p⟩ := clipped_depth S y
  refine ⟨_, (isCompact_Icc (a := -(B+n)) (b := 0) |>.prod k).image
    (retract_smooth w).continuous,fun x t h => ?_⟩
  refine ⟨(-depth S y n x t,retract w (depth S y n x t) (clipAt w S n y (tag x) (position w x))),⟨⟨neg_le_neg (p n x t h).1,neg_nonpos.mpr
    (le_max_left _ _)⟩,q n x t h⟩,?_⟩
  simp only [retract_add,add_neg_cancel,retract_zero]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.peak_near
#print axioms JSP1038.Siegel.clipped_depth
#print axioms JSP1038.Siegel.clip_box
#print axioms JSP1038.Siegel.clip_fixed
