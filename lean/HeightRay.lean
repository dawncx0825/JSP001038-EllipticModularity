import HeightGrowth
import DecayAlternating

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

open Decay
local notation "V" => Triangle.Ambient K

def ray (a : V) (x : Gi K) (r : V) :=
  fderiv ℝ (Triangle.orbit w x) r (rightField a r)

theorem ray_diff (a : V) (x : Gi K) : DifferentiableAt ℝ (ray w a x) 1 := by
  have d : ContDiffAt ℝ ∞ (Triangle.orbit w x) 1 := by
    rw [← raw_one]; exact orbit_smooth w x _
  exact ((d.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
    ((rightField a).differentiableAt)

theorem partial_aux {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E → F) (u : E →L[ℝ] E) (x z d : E)
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (x,z)) :
    ContinuousAt (fun y => fderiv ℝ (fun r => fderiv ℝ (g y) r (u r)) z d) x := by
  let R := fun (A r : E) => fderiv ℝ (g A) r (u r)
  let f := fun p : E × E => g p.1
  have q : ContDiffAt ℝ ∞ (Function.uncurry f) ((x,z),z) :=
    hg.comp (f := fun t : (E × E) × E => (t.1.1,t.2))
      ((x,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have p : ContDiffAt ℝ ∞ (fun t : E × E => fderiv ℝ (f t) t.2) (x,z) :=
    q.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  have h : ContDiffAt ℝ ∞ (Function.uncurry R) (x,z) :=
    p.clm_apply (u.contDiff.comp contDiff_snd).contDiffAt
  have b : ContDiffAt ℝ ∞ (fun A => fderiv ℝ (R A) z) x :=
    h.fderiv contDiffAt_const (by simp)
  exact b.continuousAt.clm_apply continuousAt_const

theorem ray_cont (a d : V) :
    Continuous (fun x => fderiv ℝ (ray w a x) 1 d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have p := partial_aux (extendOrbit w) (rightField a) (raw x) 1 d (smooth_orbit w x)
  simpa only [Function.comp_def,extend_orbit] using! p.comp (raw_cont.continuousAt (x := x))

theorem ray_raise (a : V) (x : Gi K) (r : ℝ) :
    ray w a (raiseBy K r * x) =ᶠ[𝓝 1] dilation w (Real.exp r) ∘ ray w a x := by
  have m : ContDiffAt ℝ 1 (Triangle.orbit w x) 1 := by
    rw [← raw_one]; exact (orbit_smooth w x _).of_le (by simp)
  filter_upwards [m.eventually (by simp)] with z hz
  have q : Triangle.orbit w (raiseBy K r * x) = fun u =>
      dilation w (Real.exp r) (Triangle.orbit w x u) + retract w (-r) 0 := by
    rw [Triangle.orbit,act_mul,raise_act]
    funext u
    change raisePos w r (Triangle.orbit w x u) =
      dilateOff w (Real.exp r) (Triangle.orbit w x u) + _
    ext i <;> simp [raisePos,retract,dilateOff]
  unfold ray
  rw [q]
  erw [fderiv_add_const (f := fun u => dilation w (Real.exp r) (Triangle.orbit w x u))]
  erw [fderiv_comp z (dilation w (Real.exp r)).differentiableAt (hz.differentiableAt (by simp)),
    (dilation w (Real.exp r)).hasFDerivAt.fderiv]
  rfl

theorem ray_growth (a d : V) {S : EndData U} {y : Gf K} {I : Type} (T : Scale I)
    (x : I → Gi K) (h : ∀ i, inside S y (x i) (T.t i)) :
    T.grows (fun i => fderiv ℝ (ray w a (x i)) 1 d) := by
  obtain ⟨P,k,q⟩ := normalize_strip (enlarged_pos S.pos) w
  choose z m e using fun i => q (x i) (h i).2.2.1 _ (T.lower i) (h i).2.2.2
  have b : T.grows (fun i => dilation w (T.t i)) :=
    T.time.mono fun i => (dilation_le w (T.lower i)).trans (Real.le_norm_self _)
  have l := b.apply (T.compact k _ (ray_cont w a d).continuousOn m)
  have r (i) : fderiv ℝ (ray w a (x i)) 1 d = dilation w (T.t i)
      (fderiv ℝ (ray w a (z i)) 1 d) := by
    rw [e,(ray_raise w a (z i) _).fderiv_eq,Real.exp_log (T.positive i)]
    erw [fderiv_comp _ (dilation w (T.t i)).differentiableAt (ray_diff w a (z i)),
      (dilation w (T.t i)).hasFDerivAt.fderiv]
    rfl
  simp only [r]
  exact l

end JSP1038.Siegel
#print axioms JSP1038.Siegel.ray_diff
#print axioms JSP1038.Siegel.ray_cont
#print axioms JSP1038.Siegel.ray_raise
#print axioms JSP1038.Siegel.ray_growth
