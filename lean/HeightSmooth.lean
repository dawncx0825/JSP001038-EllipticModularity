import HeightNormalize
import AdjointOrbit
import TriangularInverse

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


open scoped Matrix.Norms.Elementwise

local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

omit [NumberField K] in
theorem raw_cont : Continuous (raw (K := K)) :=
  continuous_pi fun v => eval_cont v

theorem raw_sec (e : Tag K) : ContDiff ℝ ∞ (raw ∘ sectionAt w e) := by
  refine contDiff_pi.mpr fun v => contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  exact section_family w e contDiff_id v i j

def extendAct (A : Triangle.Ambient K) (s : Space w) :=
  ambientPos w (A * raw (sectionAt w (tag 1) s))

omit [NumberField K] in
theorem extend_eval (x : Gi K) : extendAct w (raw x) = Triangle.act w x := by
  funext s
  rw [extendAct,← raw_mul,ambient_eval]; rfl

theorem smooth_act (x : Gi K) (s : Space w) :
    ContDiffAt ℝ ∞ (Function.uncurry (extendAct w)) (raw x,s) := by
  let m := fun p : Triangle.Ambient K × Space w => p.1 * raw (sectionAt w (tag 1) p.2)
  have a : ContDiff ℝ ∞ m := by
    apply contDiff_pi.mpr
    intro v
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    change ContDiff ℝ ∞ (fun p : Triangle.Ambient K × Space w =>
      (p.1 v * raw (sectionAt w (tag 1) p.2) v) i j)
    simp only [Matrix.mul_apply]
    exact .sum fun k _ => ((entry v i k).contDiff.comp contDiff_fst).mul
      ((entry v k j).contDiff.comp ((raw_sec w (tag 1)).comp contDiff_snd))
  have d : ContDiffAt ℝ ∞ (ambientPos w) (m (raw x,s)) := by
    change ContDiffAt ℝ ∞ _ (raw x * raw (sectionAt w (tag 1) s))
    rw [← raw_mul]
    exact ambient_smooth w _
  exact d.comp _ a.contDiffAt

def extendOrbit (A : Triangle.Ambient K) (b : Triangle.Ambient K) := extendAct w A (ambientPos w b)

omit [NumberField K] in
theorem extend_orbit (x : Gi K) : extendOrbit w (raw x) = Triangle.orbit w x := by
  unfold extendOrbit Triangle.orbit
  rw [extend_eval]; rfl

theorem smooth_orbit (x : Gi K) :
    ContDiffAt ℝ ∞ (Function.uncurry (extendOrbit w)) (raw x,1) := by
  have p : ContDiffAt ℝ ∞ (ambientPos w) 1 := by rw [← raw_one]; exact ambient_smooth w _
  exact (smooth_act w x (ambientPos w 1)).comp
    (f := fun u : Triangle.Ambient K × Triangle.Ambient K => (u.1,ambientPos w u.2)) (raw x,1)
    (contDiffAt_fst.prodMk (p.comp (f := @Prod.snd (Triangle.Ambient K) (Triangle.Ambient K)) (raw x,1) contDiffAt_snd))

theorem forward_cont : Continuous (forward w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ContDiffAt ℝ ∞ (fun A => fderiv ℝ (extendAct w A) (position w 1)) (raw x) :=
    (smooth_act w x _).fderiv contDiffAt_const (by simp)
  have q := h.continuousAt.comp (raw_cont.continuousAt (x := x))
  simpa only [Function.comp_def,extend_eval] using! q

theorem inverse_cont : Continuous (inverse w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let F := fun p : Triangle.Ambient K × Space w => extendAct w p.1
  let g := fun p : Triangle.Ambient K × Space w => p.2
  let h := fun z => (raw (z : Gi K)⁻¹,position w z)
  have d : ContDiffAt ℝ ∞ (Function.uncurry F) (h x,g (h x)) :=
    (smooth_act w x⁻¹ (position w x)).comp
      (f := fun u : (Triangle.Ambient K × Space w) × Space w => (u.1.1,u.2))
      (h x,g (h x)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have k : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (F p) (g p)) (h x) :=
    d.fderiv contDiffAt_snd (by simp)
  have a : Continuous h := (raw_cont.comp continuous_inv).prodMk (position_cont w)
  simpa only [Function.comp_def,h,F,g,extend_eval] using! k.continuousAt.comp (a.continuousAt (x := x))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.smooth_act
#print axioms JSP1038.Siegel.smooth_orbit
#print axioms JSP1038.Siegel.forward_cont
#print axioms JSP1038.Siegel.inverse_cont
