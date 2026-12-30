import HeightContinuity
import HeightBounds
import DecayModerate
import CuspPullback
import HeightDetection
import HeightSection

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
    (S : EndData U) (y : Gf K)

def clippedPoint (n : ℕ) (x : Gi K) :=
  sectionAt w (tag x) (clipAt w S n y (tag x) (position w x))

def transportAt (n : ℕ) (x : Gi K) (l : Fin j) :=
  inverse w (clippedPoint w S y n x)
    (fderiv ℝ (clipAt w S n y (tag x)) (position w x) (stepAt w a s x l))

theorem shrink_value (n : ℕ) (x : Gi K) :
    values w ((archComplex w).evaluate j (shrink w S n u) y) a s x =
      readAt w j ((archComplex w).evaluate j u y) (clippedPoint w S y n x)
        (transportAt w a s S y n x) := by
  let e := tag x
  let r := position w x
  let f := (archComplex w).evaluate j u y
  change ((clipChange w S n y e).pull j (f e)).val r (stepAt w a s x) = _
  rw [Domain.Change.pull_eval _ _ (show r ∈ (domain w).U from Set.mem_univ _),
    Domain.Change.trans,← recoverSection w f]
  rfl

theorem moderate_all (v : B → Space w) (h : Submodule.span ℝ (Set.range v) = ⊤)
    [Fintype B]
    (b : ∀ r : Fin j → B, ∃ C : ℝ, ∀ n x t, inside S y x t →
      ‖readAt w j ((archComplex w).evaluate j u y) (clippedPoint w S y n x) (v ∘ r)‖ ≤ C) :
    moderate S y (fun n => values w ((archComplex w).evaluate j (shrink w S n u) y) a s) := by
  intro I T x n hx
  simp only [shrink_value]
  have k : T.grows (fun i => readAt w j ((archComplex w).evaluate j u y)
      (clippedPoint w S y (n i) (x i))) := by
    apply Scale.grows.detect h
    intro r
    obtain ⟨C,c⟩ := b r
    exact T.bounded (fun i => c (n i) _ _ (hx i))
  obtain ⟨C,c⟩ := clip_linear_bound w S y
  have g : T.grows (fun i => fderiv ℝ (clipAt w S (n i) y (tag (x i))) (position w (x i))) :=
    T.bounded (fun i => c (n i) _ _ (hx i))
  refine k.alt (a := fun i => transportAt w a s S y (n i) (x i)) ?_
  intro l
  exact (inverse_growth w S y T x hx n).apply (g.apply ((forward_growth w S y T x hx).apply
    (T.const (projectTangent w (a (s l))))))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.shrink_value
#print axioms JSP1038.Siegel.moderate_all
