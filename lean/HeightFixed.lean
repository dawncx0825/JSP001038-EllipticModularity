import HeightContinuity
import HeightBounds
import DecayModerate
import CuspPullback

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


open Decay
open scoped Matrix.Norms.Elementwise

local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

variable {B : Type} {j : ℕ} (u : (archComplex w).Total U)
    (a : B → Triangle.Ambient K) (s : Fin j → B)
    (S : EndData U) (n : ℕ) (y : Gf K)
    {I : Type} (T : Scale I) (x : I → Gi K) (h : ∀ i, inside S y (x i) (T.t i))

include h in
theorem growth_step (l : Fin j) : T.grows (fun i => stepAt w a s (x i) l) :=
  (forward_growth w S y T x h).apply (T.const (projectTangent w (a (s l))))

include h in
theorem growth_coeff :
    let f := (archComplex w).evaluate j (shrink w S n u) y
    T.grows (fun i => coeffAt w f (x i)) ∧ T.grows (fun i => coeffDiff w f (x i)) := by
  obtain ⟨C,k⟩ := pull_bound w S y n ((archComplex w).evaluate j u y)
  exact ⟨T.bounded (B := C) (fun i => (k _ _ (h i)).1),
    T.bounded (B := C) (fun i => (k _ _ (h i)).2)⟩

theorem moderate_fixed :
    moderate S y (fun _ : Unit => values w
      ((archComplex w).evaluate j (shrink w S n u) y) a s) := by
  intro I T x _ h
  exact (growth_coeff (j := j) w u S n y T x h).1.alt
    (a := fun i => stepAt w a s (x i)) (growth_step w a s S y T x h)

theorem moderate_jet (d : Triangle.Ambient K) :
    moderate S y (fun _ : Unit => fun z => fderiv ℝ
      (observe w ((archComplex w).evaluate j (shrink w S n u) y) a z s) 1 d) := by
  intro I T x _ h
  let f := (archComplex w).evaluate j (shrink w S n u) y
  change T.grows (fun i => fderiv ℝ (observe w f a (x i) s) 1 d)
  rw [funext (fun i => jet_eval w f a s d (x i))]
  obtain ⟨c,k⟩ := growth_coeff (j := j) w u S n y T x h
  have e := growth_step w a s S y T x h
  refine ((k.apply ((forward_growth w S y T x h).apply (T.const
    (projectTangent w d)))).alt (a := fun i => stepAt w a s (x i)) e).add ?_
  refine Scale.grows.sum (a := fun l i => coeffAt w f (x i)
    (Function.update (stepAt w a s (x i)) l (stepDiff w a s d (x i) l))) ?_ _
  intro l
  refine c.alt (a := fun i =>
    Function.update (stepAt w a s (x i)) l (stepDiff w a s d (x i) l)) ?_
  intro r
  by_cases z : r = l
  · subst r
    simp only [Function.update_self]
    exact ray_growth w _ d T x h
  · simpa only [Function.update_of_ne z] using e r

end JSP1038.Siegel
#print axioms JSP1038.Siegel.growth_coeff
#print axioms JSP1038.Siegel.moderate_fixed
#print axioms JSP1038.Siegel.moderate_jet
