import HeightShifted
import DecayGrowth

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)



local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

open Decay
variable (S : EndData U) (y : Gf K) {j : ℕ}

theorem clip_linear_bound :
    ∃ C : ℝ, ∀ n x t, inside S y x t →
      ‖fderiv ℝ (clipAt w S n y (tag x)) (position w x)‖ ≤ C := by
  have c : ContDiff ℝ ∞ (fun b => fderiv ℝ (increment w b) 0) :=
    (increment_smooth w).fderiv contDiff_const (by simp)
  obtain ⟨C,k⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    c.continuous.continuousOn
  refine ⟨C,fun n x t h => ?_⟩
  have q : Adelic.mk U (panel w y (tag x) (position w x)) ∈ stripSet S := by
    erw [panel_eq w (y,x)]; exact h.1
  obtain ⟨b,m,e,_⟩ := shifted_germ (j := 0) w S n y _ _ q
  rw [e]
  exact k b m

theorem bound_both {E F X J : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [TopologicalSpace X] [Finite J] {P : Set X} (h : IsCompact P) (f : J → X → E × F)
    (c : ∀ j, Continuous (f j)) :
    ∃ C : ℝ, ∀ j, ∀ z ∈ P, ‖(f j z).1‖ ≤ C ∧ ‖(f j z).2‖ ≤ C := by
  obtain ⟨C,b⟩ := (isCompact_iUnion fun j => h.image (c j).norm).bddAbove
  exact ⟨C,fun j z m => norm_prod_le_iff.mp (b (Set.mem_iUnion.mpr ⟨j,z,m,rfl⟩))⟩

theorem pull_bound (n : ℕ) (u : Family w j) :
    ∃ C : ℝ, ∀ x t, inside S y x t →
      let a := ((clipChange w S n y (tag x)).pull j (u (tag x))).val
      ‖a (position w x)‖ ≤ C ∧ ‖fderiv ℝ a (position w x)‖ ≤ C := by
  obtain ⟨A,k,h⟩ := clip_fixed w S y n
  let := tags_finite (K := K)
  let P := A ×ˢ Set.Icc (-1 : ℝ) 2
  have p : IsCompact P := k.prod isCompact_Icc
  let F := fun (e : Tag K) (z : Space w × ℝ) =>
    (shifted w (u e) z 0,fderiv ℝ (shifted w (u e) z) 0)
  have c (e) : Continuous (F e) := by
    have r := shifted_smooth w (u e)
    have d : ContDiff ℝ ∞ (fun z => fderiv ℝ (shifted w (u e) z) 0) :=
      r.fderiv contDiff_const (by simp)
    exact (r.continuous.comp (continuous_id.prodMk continuous_const)).prodMk d.continuous
  obtain ⟨C,b⟩ := bound_both p F c
  refine ⟨C,fun x t g => ?_⟩
  have q : Adelic.mk U (panel w y (tag x) (position w x)) ∈ stripSet S := by
    erw [panel_eq w (y,x)]; exact g.1
  obtain ⟨a,m,_,v⟩ := shifted_germ (j := j) w S n y _ _ q
  have l := v (u (tag x))
  dsimp only
  rw [l.fderiv_eq,l.eq_of_nhds,fderiv_comp_sub,sub_self]
  exact b (tag x) (_,a) ⟨h x t g,m⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.clip_linear_bound
#print axioms JSP1038.Siegel.pull_bound
