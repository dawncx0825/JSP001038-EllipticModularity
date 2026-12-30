import HeightRay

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

variable {B : Type} {j : ℕ} (u : Family w j) (a : B → Triangle.Ambient K) (s : Fin j → B)

def coeffAt (x : Gi K) := (u (tag x)).val (position w x)
def coeffDiff (x : Gi K) := fderiv ℝ (u (tag x)).val (position w x)
def stepAt (x : Gi K) (i : Fin j) := forward w x (projectTangent w (a (s i)))
def stepDiff (d : Triangle.Ambient K) (x : Gi K) (i : Fin j) := fderiv ℝ (ray w (a (s i)) x) 1 d

theorem jet_eval (d : Triangle.Ambient K) (x : Gi K) :
    fderiv ℝ (observe w u a x s) 1 d =
      coeffDiff w u x (forward w x (projectTangent w d)) (stepAt w a s x) +
      ∑ i, coeffAt w u x (Function.update (stepAt w a s x) i (stepDiff w a s d x i)) := by
  have p : DifferentiableAt ℝ (Triangle.orbit w x) 1 := by
    rw [← raw_one]
    exact (orbit_smooth w x _).differentiableAt (by simp)
  have q := ((u (tag x)).property.1 (Triangle.orbit w x 1) (Set.mem_univ _)).differentiableAt
    (by simp)
  have r (i) := ray_diff w (a (s i)) x
  have h := fderiv_continuousAlternatingMap_apply_apply (q.comp 1 p) r d
  rw [fderiv_comp _ q p,ContinuousLinearMap.comp_apply] at h
  have t : fderiv ℝ (Triangle.orbit w x) 1 d = forward w x (projectTangent w d) := by
    simpa only [show rightField d 1 = d from one_mul d] using orbit_at_one w x d
  have l (i) : ray w (a (s i)) x 1 = stepAt w a s x i := orbit_at_one w x _
  simp only [Function.comp_apply,l,orbit_zero] at h
  erw [t] at h
  exact h

theorem tag_local (x : Gi K) : ∀ᶠ z in 𝓝 x, tag z = tag x := by
  let := tags_finite (K := K)
  have h : Continuous (tag (K := K)) := (continuous_pi fun v => orient_cont v).subtype_mk _
  exact h.continuousAt ((isOpen_discrete {tag x}).mem_nhds (Set.mem_singleton _))

theorem coeff_cont : Continuous (coeffAt w u) ∧ Continuous (coeffDiff w u) := by
  have q (e) : ContDiff ℝ ∞ (u e).val :=
    contDiff_iff_contDiffAt.mpr fun z => (u e).property.1 z (Set.mem_univ _)
  constructor <;> apply continuous_iff_continuousAt.mpr <;> intro x
  · apply ((q (tag x)).continuous.comp (position_cont w)).continuousAt.congr
    filter_upwards [tag_local x] with z hz
    simp only [Function.comp_apply,coeffAt,hz]
  · apply (((q (tag x)).fderiv_right (m := ∞) (by simp)).continuous.comp
      (position_cont w)).continuousAt.congr
    filter_upwards [tag_local x] with z hz
    simp only [Function.comp_apply,coeffDiff,hz]

theorem step_cont : Continuous (stepAt w a s) :=
  continuous_pi fun _ => (forward_cont w).clm_apply continuous_const

theorem read_cont : Continuous (values w u a s) :=
  (coeff_cont w u).1.eval (step_cont w a s)

theorem jet_cont (d : Triangle.Ambient K) : Continuous (fun x => fderiv ℝ (observe w u a x s) 1 d) := by
  simp only [jet_eval]
  have q := (forward_cont w).clm_apply (continuous_const (y := projectTangent w d))
  refine (((coeff_cont w u).2.clm_apply q).eval (step_cont w a s)).add
    (continuous_finsetSum _ fun i _ => (coeff_cont w u).1.eval ?_)
  apply continuous_pi
  intro k
  by_cases h : k = i
  · subst k; simp only [Function.update_self]; exact ray_cont w _ _
  · simp only [Function.update_of_ne h]
    exact (continuous_apply k).comp (step_cont w a s)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.jet_eval
#print axioms JSP1038.Siegel.tag_local
#print axioms JSP1038.Siegel.coeff_cont
#print axioms JSP1038.Siegel.read_cont
#print axioms JSP1038.Siegel.jet_cont
