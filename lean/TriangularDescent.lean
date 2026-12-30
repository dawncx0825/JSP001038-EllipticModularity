import TriangularInverse
import TriangularGluing

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

variable {n : ℕ}

theorem forward_mul (g b : Gi K) (hb : atInfinity b) :
    forward w (g*b) = (forward w g).comp (forward w b) := by
  have e := (same_pos w 1 b hb).2
  rw [one_mul] at e
  rw [forward,push_mul,act_eval,mul_one,e]
  rfl

theorem read_covariant (a : Family w n) (g b : Gi K) (hb : atInfinity b) :
    readAt w n a (g*b) = (readAt w n a g).compContinuousLinearMap (forward w b) := by
  change ((a (tag (g*b))).val (position w (g*b))).compContinuousLinearMap _ = _
  rw [(same_pos w g b hb).1,(same_pos w g b hb).2,forward_mul w g b hb]
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem read_range (f : Gi K → Coeff (Space w) n) :
    f ∈ Set.range (readAt w n) ↔
      (∀ e, ContDiff ℝ ∞ (fun s => f (sectionAt w e s))) ∧
      (∀ g b, atInfinity b → f (g*b) = (f g).compContinuousLinearMap (forward w b)) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨fun e => ?_,read_covariant w a⟩
    have h : ContDiff ℝ ∞ (a e).val := contDiff_iff_contDiffAt.mpr
      (fun s => (a e).property.1 s (Set.mem_univ _))
    have k : ContDiff ℝ ∞ (Function.uncurry (fun s => act w (sectionAt w e s))) :=
      position_family w ((section_family w e contDiff_fst).mul
        (section_family w (tag 1) contDiff_snd))
    have hf : ContDiff ℝ ∞ (fun s => forward w (sectionAt w e s)) :=
      k.fderiv contDiff_const (by simp)
    have he (s : Space w) : readAt w n a (sectionAt w e s) =
        ((a e).val s).compContinuousLinearMap (forward w (sectionAt w e s)) := by
      change ((a (tag _)).val (position w _)).compContinuousLinearMap _ = _
      rw [tag_section,pos_section]
    simp only [he]
    exact Domain.smooth_comp.comp (h.prodMk hf)
  · rintro ⟨h,cov⟩
    have sm (e : Tag K) : ContDiff ℝ ∞ (back w f e) :=
      Domain.smooth_comp.comp ((h e).prodMk (inverse_smooth w e))
    let a : Family w n := fun e => ⟨back w f e,fun _ _ => (sm e).contDiffAt,
      fun _ k => (k (Set.mem_univ _)).elim⟩
    refine ⟨a,?_⟩
    funext g
    obtain ⟨b,hb,r⟩ := same_rep w g
    have e : readAt w n a (g*b) = f (g*b) := by
      rw [r]
      change ((a (tag _)).val (position w _)).compContinuousLinearMap _ = _
      rw [tag_section,pos_section]
      apply ContinuousAlternatingMap.ext
      intro u
      let x := sectionAt w (tag g) (position w g)
      change f x (((inverse w x).comp (forward w x)) ∘ u) = _
      rw [inverse_forward]
      rfl
    rw [read_covariant w a g b hb,cov g b hb] at e
    apply ContinuousAlternatingMap.ext
    intro u
    have t := DFunLike.congr_fun e (inverse w b ∘ u)
    change readAt w n a g (((forward w b).comp (inverse w b)) ∘ u) =
      f g (((forward w b).comp (inverse w b)) ∘ u) at t
    rw [forward_inverse] at t
    exact t

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.read_covariant
#print axioms JSP1038.Flat.Triangle.read_range
