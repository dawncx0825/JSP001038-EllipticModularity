import TriangularCycles
import JSP1038.HalfTwist

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Sections NumberField FiniteTensor
open scoped TensorProduct
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K] {w : InfinitePlace K}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Gf K) V}
variable {n : ℕ} (o : Origin (archComplex w) π n)
abbrev small (U : Level K) := (actualTower (maximal K)).good U

def classes (c : ClosedAtOrigin o)
    (f : ∀ U : Level K, small U → FiniteDimensional ℚ (Period.H U n))
    (p : ∀ U, small U → NoExact o U)
    (s : ∀ x, ∃ U, x ∈ invariants π U) : LevelClasses π n where
  good := small
  cofinal := (actualTower (maximal K)).cofinal
  smooth := s
  cls U h :=
    letI := f U h
    (Period.periods U n).symm.toLinearMap.comp (periodMap o c (baseGood (maximal K) U h))
  detect U h x hx := by
    let := f U h
    apply period_injective o c (baseGood (maximal K) U h) (p U h)
    rw [map_zero]
    exact (Period.periods U n).symm.injective (hx.trans (map_zero _).symm)
  natural U L h k g a x := by
    let := f U h
    let := f L k
    apply (Period.periods L n).injective
    apply LinearMap.ext
    intro z
    simp only [Period.natural,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact (translate_period o c (baseGood (maximal K) U h)
      (baseGood (maximal K) L k) g a x z).symm

local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem bottom_classes (π : Representation ℂ (Gf K) V)
    (a : Origin (archComplex w) ((Tangent.arch K).action π) (bottomDegree K))
    (c : ClosedAtOrigin a)
    (f : ∀ U : Level K, small U → FiniteDimensional ℚ (Period.H U (bottomDegree K)))
    (p : ∀ U, small U → NoExact a U) (s : ∀ x, ∃ U, x ∈ invariants π U) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) := by
  obtain ⟨b,hb,he⟩ := embeds_of_classes (classes a c f p ((Tangent.arch K).smooth s))
  have h : Embeds (Copies π) (targetAction K (bottomDegree K)) := by
    let A := Tangent.arch K
    refine ⟨b.comp A.split.symm.toLinearMap,hb.comp A.split.symm.injective,fun g x => ?_⟩
    obtain ⟨x,rfl⟩ := A.split.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,← A.translate,
      LinearEquiv.symm_apply_apply]
    exact he g x
  exact ⟨h,single_of_copies h⟩

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.classes
#print axioms JSP1038.Flat.Triangle.bottom_classes
