import HeightAffine

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


def cap (x : ℝ) := min 2 (max (-1) x)

theorem cap_bound (x : ℝ) : cap x ∈ Set.Icc (-1 : ℝ) 2 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem cutoff_diff {r m d : ℝ} (p : |d| < 1) :
    cutoff m (r+d) - cutoff m r =
      cutoff 0 (cap (r-m)+d) - cutoff 0 (cap (r-m)) := by
  have a := abs_lt.mp p
  unfold cap
  rcases le_total (r-m) (-1) with b|b
  · rw [max_eq_left b,min_eq_right (by norm_num),cutoff_zero (show r+d ≤ m by linarith),
      cutoff_zero (show r ≤ m by linarith),cutoff_zero (show -1+d ≤ 0 by linarith),
      cutoff_zero (show (-1 : ℝ) ≤ 0 by norm_num)]
  rw [max_eq_right b]
  rcases le_total 2 (r-m) with c|c
  · rw [min_eq_left c,cutoff_full (show m+1 ≤ r+d by linarith),
      cutoff_full (show m+1 ≤ r by linarith),cutoff_full (show 0+1 ≤ 2+d by linarith),
      cutoff_full (show (0 : ℝ)+1 ≤ 2 by norm_num)]
    ring
  rw [min_eq_right c]
  simp only [cutoff,sub_zero,show r+d-m = r-m+d by ring]


local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

def increment (b : ℝ) (z : Space w) : Space w :=
  retract w (cutoff 0 (b+slope w z) - cutoff 0 b) z

theorem increment_smooth : ContDiff ℝ ∞ (Function.uncurry (increment w)) := by
  have q : ContDiff ℝ ∞ (cutoff 0) := by
    unfold cutoff
    simp only [sub_zero]
    exact Real.smoothTransition.contDiff.mul contDiff_id
  exact (retract_smooth w).comp (((q.comp (contDiff_fst.add
    ((slope w).contDiff.comp contDiff_snd))).sub (q.comp contDiff_fst)).prodMk contDiff_snd)

variable (S : EndData U) (n : ℕ) (y : Gf K) (e : Tag K)

theorem clip_germ (s : Space w) (h : Adelic.mk U (panel w y e s) ∈ stripSet S) :
    ∃ b ∈ Set.Icc (-1 : ℝ) 2, ∀ᶠ z in 𝓝 s,
      clipAt w S n y e z = clipAt w S n y e s + increment w b (z-s) := by
  let r := peak U (panel w y e s)
  let m := S.H+n
  refine ⟨_,cap_bound (r-m),?_⟩
  have p : Continuous (fun z => |slope w (z-s)|) :=
    ((slope w).continuous.comp (continuous_id.sub continuous_const)).abs
  have c := (show Continuous (Adelic.mk U) from continuous_quot_mk).comp (panel_cont w y e)
  filter_upwards [c.continuousAt.eventually ((strip_open S).eventually_mem h),
    p.continuousAt.eventually (gt_mem_nhds (show |slope w (s-s)| < 1 by simp))] with z hz a
  have g (u : Space w) (hu : Adelic.mk U (panel w y e u) ∈ stripSet S) :
      clipAt w S n y e u = retract w (cutoff m (peak U (panel w y e u))) u := by
    rw [clipAt,clip_eq w S n hu]
    change retract w _ (position w (sectionAt w e u)) = _
    rw [pos_section]
  have l : peak U (panel w y e z) = r + slope w (z-s) := by
    rw [show r = peak U (panel w y e s) from rfl,peak_panel,peak_panel,map_sub]
    ring
  rw [g z hz,g s h,l,increment,← cutoff_diff a]
  change retract w (cutoff m (r+slope w (z-s))) z =
    retract w (cutoff m r) s + retract w _ (z-s)
  ext v <;> simp [retract]
  ring

end JSP1038.Siegel
#print axioms JSP1038.Siegel.cutoff_diff
#print axioms JSP1038.Siegel.increment_smooth
#print axioms JSP1038.Siegel.clip_germ
