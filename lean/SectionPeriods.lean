import JSP1038.GradedSections
import JSP1038.BettiNatural

/-! Comparison of invariant sections with singular periods. Truncation and
boundary estimates enter only when proving nonvanishing of specific classes. -/
noncomputable section
namespace JSP1038.Adelic.Sections.ArchComplex
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] {U L : Level K} {n : ℕ}
variable (A : ArchComplex K)

abbrev cycles (U : Level K) (n : ℕ) := A.degree U n ⊓ LinearMap.ker (A.diff U)

def includeCycles (U : Level K) (n : ℕ) : A.cycles U n →ₗ[ℂ] A.degree U n :=
  Submodule.inclusion inf_le_left

variable (B : Good U) (s : ∀ k, A.Average U k)

theorem up_chain (k : ℕ) (x : A.degree U k) :
    ((A.resolution B s).d k).hom (A.up U k x) =
      A.up U (k+1) ⟨A.diff U x.val, A.raises U k x⟩ := rfl

theorem invariant_cycle (x : A.cycles U n) :
    (A.resolution B s).IsClosedInvariant₂ n (A.up U n (A.includeCycles U n x)) := by
  refine ⟨(A.fixed U _ _).2 ⟨_,rfl⟩,?_⟩
  rw [A.up_chain B s]
  have h : (⟨A.diff U (A.includeCycles U n x).val,A.raises U n _⟩ : A.degree U (n+1)) = 0 :=
    Subtype.ext x.property.2
  rw [h,map_zero]
  rfl

def groupClass (n : ℕ) : A.cycles U n →ₗ[ℂ] groupCohomology (cover B).resolutionC.M n :=
  classMap (A.resolution B s) ((A.up U n).comp (A.includeCycles U n)) (A.invariant_cycle B s)

def periods (n : ℕ) : A.cycles U n →ₗ[ℂ] Period.complexDual (Period.H U n) :=
  (Period.fromGroup (cover B) n).comp (A.groupClass B s n)

theorem exact_of_vanishing (x : A.cycles U n) (h : A.periods B s n x = 0) :
    x.val ∈ LinearMap.range (A.diff U) := by
  have hz : A.groupClass B s n x = 0 :=
    Period.faithful (cover B) n (h.trans (map_zero _).symm)
  cases n with
  | zero =>
    have he := cl_zero (A.resolution B s) _ (A.invariant_cycle B s x) hz
    have e := A.faithful U 0 (he.trans (map_zero _).symm)
    exact ⟨0,(map_zero _).trans (congrArg Subtype.val e).symm⟩
  | succ k =>
    obtain ⟨v,hv,he⟩ := (cl_ker k (A.resolution B s) _ (A.invariant_cycle B s x)).mp hz
    obtain ⟨y,rfl⟩ := (A.fixed U _ _).1 hv
    rw [A.up_chain B s] at he
    exact ⟨y.val,congrArg Subtype.val (A.faithful U _ he)⟩

def shiftCycles (g : Gf K) (a : Fits U L g) (n : ℕ) :
    A.cycles U n →ₗ[ℂ] A.cycles L n where
  toFun x := ⟨A.shift g a x.val,A.graded g a _ x.property.1, by
    change A.diff L (A.shift g a x.val) = 0
    rw [A.commute,show A.diff U x.val = 0 from x.property.2,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r _ := Subtype.ext (map_smul _ r _)

theorem periods_shift (D : Good L) (t : ∀ k, A.Average L k)
    (g : Gf K) (a : Fits U L g) (x : A.cycles U n) (z : Period.H L n) :
    A.periods D t n (A.shiftCycles g a n x) z =
      A.periods B s n x (Period.pushH n (rightMap g a) z) := by
  have e : A.groupClass D t n (A.shiftCycles g a n x) =
      groupCohomology.map (.id (RationalGroup K)) (lift B D g a).morC.fM n
        (A.groupClass B s n x) :=
    cl_nat n _ _ (A.translate B D s t g a) _ (A.invariant_cycle B s x)
  exact (congrArg (fun u => Period.fromGroup (cover D) n u z) e).trans
    (Period.natural_group (lift B D g a) (A.groupClass B s n x) z)

end JSP1038.Adelic.Sections.ArchComplex
#print axioms JSP1038.Adelic.Sections.ArchComplex.exact_of_vanishing
#print axioms JSP1038.Adelic.Sections.ArchComplex.periods_shift
