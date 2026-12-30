import DescentRestriction

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

variable (r : RegularCut w W)

include r in
theorem vanish_d {a : Family w n} {y : Gf K} {t : Tuples (RationalGroup K) p}
    (h : ∀ x, active W t (y,x) → readAt w n a x = 0)
    (x : Gi K) (hx : active W t (y,x)) :
    readAt w (n+1) (fun e => (domain w).d n (a e)) x = 0 := by
  have k := active_open w r t y (tag x) (position w x) (active_rep w t y x hx)
  have hg : (a (tag x)).val =ᶠ[𝓝 (position w x)] (0 : Space w → Coeff (Space w) n) := by
    filter_upwards [k] with z hz
    rw [← recoverSection w a,h _ hz]
    rfl
  have u : ((domain w).d n (a (tag x))).val (position w x) = 0 := by
    rw [Domain.d_eval _ _ (show position w x ∈ (domain w).U from Set.mem_univ _),
      extDeriv,hg.fderiv_eq (𝕜 := ℝ)]
    simp
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Space w) ℂ)
  change (((domain w).d n (a (tag x))).val (position w x)).compContinuousLinearMap
    (forward w x) = 0
  rw [u]
  rfl

variable (B : Good U)

abbrev WindowResolution :=
  (archComplex w).resolution B (fun i => (chart w W r i).average)

def windows : Windows (WindowResolution w r B) where
  vanish := vanished w r
  empty := vanished_empty w r
  vertical := by
    intro n p F h t x hx
    let v : SForm w U n := F t
    exact vanish_d w r (a := v.val x.1) (t := t) (y := x.1)
      (fun z hz => h t (x.1,z) hz) x.2 hx
  avg n := (chart w W r n).average.sum
  equiv n := (chart w W r n).average.equiv
  constant n := (chart w W r n).average.const
  restrict := vanished_shrink w r

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.vanish_d
#print axioms JSP1038.Flat.Triangle.windows
