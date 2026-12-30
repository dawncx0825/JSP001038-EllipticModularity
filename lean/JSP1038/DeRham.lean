import JSP1038.BettiNatural
import JSP1038.Cuspidal

/-! Comparison via two resolutions of functions constant on path components.
No integration of smooth forms over arbitrary continuous simplices is used. -/
noncomputable section
namespace JSP1038
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] {Γ : Type} [Group Γ]
variable {U L : Level K} {n : ℕ} {C : FreeCover Γ U} {D : FreeCover Γ L}
  {p : TopCat.of (Y L) ⟶ TopCat.of (Y U)}

structure FormResolution (C : FreeCover Γ U) where
  S : Slab
  degree : ℕ → Submodule ℂ S.W
  raises : ∀ k (x : degree k), S.d x.val ∈ degree (k+1)
  R : AcyclicResolution₂ ℂ Γ
  coeff : R.M ≅ C.resolutionC.M
  up : ∀ k, degree k →ₗ[ℂ] R.X k
  inj : ∀ k, Function.Injective (up k)
  fixed : ∀ k v, (∀ g, (R.X k).ρ g v = v) ↔ v ∈ Set.range (up k)
  chain : ∀ k x, (R.d k).hom (up k x) = up (k+1) ⟨S.d x.val, raises k x⟩

namespace FormResolution
variable (A : FormResolution C)

abbrev closed (n : ℕ) := A.degree n ⊓ LinearMap.ker A.S.d
def forget (n : ℕ) : A.closed n →ₗ[ℂ] A.degree n :=
  Submodule.inclusion inf_le_left

theorem good (x : A.closed n) :
    A.R.IsClosedInvariant₂ n (A.up n (A.forget n x)) := by
  refine ⟨(A.fixed _ _).2 ⟨_,rfl⟩,?_⟩
  rw [A.chain]
  have h : (⟨A.S.d (A.forget n x).val,A.raises n _⟩ : A.degree (n+1)) = 0 :=
    Subtype.ext x.property.2
  rw [h,map_zero]

def toGroup (n : ℕ) : A.closed n →ₗ[ℂ] groupCohomology A.R.M n :=
  classMap A.R ((A.up n).comp (A.forget n)) A.good

theorem zero_class (x : A.closed n) (h : A.toGroup n x = 0) :
    x.val ∈ LinearMap.range A.S.d := by
  cases n with
  | zero =>
    have hz := cl_zero A.R _ (A.good x) h
    have e := A.inj 0 (hz.trans (map_zero _).symm)
    exact ⟨0,(map_zero _).trans (congrArg Subtype.val e).symm⟩
  | succ k =>
    obtain ⟨v,hv,he⟩ := (cl_ker k A.R _ (A.good x)).mp h
    obtain ⟨y,rfl⟩ := (A.fixed _ _).1 hv
    rw [A.chain] at he
    exact ⟨y.val,congrArg Subtype.val (A.inj _ he)⟩

def transport (n : ℕ) : groupCohomology A.R.M n ≅ groupCohomology C.resolutionC.M n where
  hom := groupCohomology.map (.id Γ) A.coeff.hom n
  inv := groupCohomology.map (.id Γ) A.coeff.inv n
  hom_inv_id := by
    rw [← groupCohomology.map_id_comp,Iso.hom_inv_id]
    exact groupCohomology.map_id (B := A.R.M) (n := n)
  inv_hom_id := by
    rw [← groupCohomology.map_id_comp,Iso.inv_hom_id]
    exact groupCohomology.map_id (B := C.resolutionC.M) (n := n)

def compare (n : ℕ) : A.closed n →ₗ[ℂ] Period.complexDual (Period.H U n) :=
  (Period.fromGroup C n).comp ((A.transport n).hom.hom.comp (A.toGroup n))

theorem reflects (x : A.closed n) (h : A.compare n x = 0) :
    x.val ∈ LinearMap.range A.S.d := by
  apply A.zero_class x
  apply (ModuleCat.mono_iff_injective (A.transport n).hom).mp inferInstance
  apply Period.faithful C n
  rw [map_zero,map_zero]
  exact h

def level (n : ℕ) [FiniteDimensional ℚ (Period.H U n)] : DeRhamLevel U n where
  S := A.S
  degree := A.degree n
  integrate := A.compare n
  deRham := A.reflects

/-- Naturality requires only pullback on the two complexes and agreement
on coefficient functions. No naturality on cohomology is assumed. -/
structure Pull (B : FormResolution D) (f : C.Lift D p) (n : ℕ) where
  map : A.closed n →ₗ[ℂ] B.closed n
  F : AcyclicResolution₂.Mor A.R B.R
  on_forms : ∀ x, (F.f n).hom (A.up n (A.forget n x)) =
    B.up n (B.forget n (map x))
  on_components : F.fM ≫ B.coeff.hom = A.coeff.hom ≫ f.morC.fM

variable {A} {B : FormResolution D} {f : C.Lift D p}
theorem natural (P : A.Pull B f n) (x : A.closed n) (z : Period.H L n) :
    B.compare n (P.map x) z = A.compare n x (Period.pushH n p z) := by
  have e : B.toGroup n (P.map x) =
      groupCohomology.map (.id Γ) P.F.fM n (A.toGroup n x) := by
    have e := cl_nat n _ _ P.F _ (A.good x)
    rw [P.on_forms] at e
    exact e
  have sq : groupCohomology.map (.id Γ) P.F.fM n ≫ (B.transport n).hom =
      (A.transport n).hom ≫ groupCohomology.map (.id Γ) f.morC.fM n := by
    simp only [transport,← groupCohomology.map_id_comp,P.on_components]
  have h := ConcreteCategory.congr_hom sq (A.toGroup n x)
  change Period.fromGroup D n ((B.transport n).hom (B.toGroup n (P.map x))) z = _
  rw [e]
  exact (congrArg (fun u => Period.fromGroup D n u z) h).trans
    (Period.natural_group f ((A.transport n).hom (A.toGroup n x)) z)
end FormResolution
end JSP1038
