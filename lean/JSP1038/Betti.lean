import JSP1038.ComplexCover
import JSP1038.Periods
/-! A complex group cohomology class gives a functional on the rational
singular homology of the quotient. This construction avoids interchanging
scalar extension with an infinite product. -/
noncomputable section
namespace JSP1038
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [NumberField K] {Γ : Type} [Group Γ]
variable {U L : Level K} {n : ℕ}

def classMap {V : Type} [AddCommGroup V] [Module ℂ V] (R : AcyclicResolution₂ ℂ Γ)
    (u : V →ₗ[ℂ] R.X n) (h : ∀ x, R.IsClosedInvariant₂ n (u x)) :
    V →ₗ[ℂ] groupCohomology R.M n where
  toFun x := R.cl n (u x)
  map_add' x y := by
    simpa only [map_add,one_smul] using cl_lin n R _ _ (1 : ℂ) (h x) (h y)
  map_smul' c x := by
    have h0 : R.cl n (u 0) = 0 := by
      have e := cl_lin n R _ _ (1 : ℂ) (h 0) (h 0)
      simp only [map_zero,one_smul,add_zero] at e ⊢
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [map_zero] at h0
    simpa only [map_zero,map_smul,h0,add_zero,RingHom.id_apply] using
      cl_lin n R _ _ c (h x) (h 0)

namespace Period
open FreeCover
def evalC (U : Level K) (n : ℕ) : Co U n ≃ₗ[ℂ] complexDual (Ch U n) :=
  Finsupp.llift ℂ ℚ ℂ _

def diff (U : Level K) (n : ℕ) : Co U n →ₗ[ℂ] Co U (n+1) where
  toFun := deltaC (X := TopCat.of (Y U))
  map_add' _ _ := by funext; simp [deltaC,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext s
    simp only [deltaC,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def closed (U : Level K) (n : ℕ) := LinearMap.ker (diff U n)

theorem mateC (c : Co U n) :
    evalC U (n+1) (diff U n c) = (evalC U n c).comp (face U n) := by
  apply (evalC U _).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext s
  change deltaC (X := TopCat.of (Y U)) c s = evalC U n c (face U n (Finsupp.single s 1))
  rw [face,on_one,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Algebra.smul_def]
  have e : ∀ t, evalC U n c (Finsupp.single t 1) = c t :=
    fun t => congrFun ((evalC U n).symm_apply_apply c) t
  simp only [e,map_pow,map_neg,map_one]

def valueC (c : closed U n) : complexDual (H U n) :=
  (bd U n).liftQ ((evalC U n c.val).comp (Z U n).subtype) (by
    rintro _ ⟨z,rfl⟩
    change evalC U n c.val (face U n z) = 0
    have h := DFunLike.congr_fun (mateC c.val) z
    rw [show diff U n c.val = 0 from c.property, map_zero] at h
    exact h.symm)

def restrictC (U : Level K) (n : ℕ) : closed U n →ₗ[ℂ] complexDual (H U n) where
  toFun := valueC
  map_add' c d := by
    apply LinearMap.ext; intro t
    obtain ⟨z,rfl⟩ := (bd U n).mkQ_surjective t
    change evalC U n (c.val + d.val) z.val = evalC U n c.val z.val + evalC U n d.val z.val
    rw [map_add,LinearMap.add_apply]
  map_smul' a c := by
    apply LinearMap.ext; intro t
    obtain ⟨z,rfl⟩ := (bd U n).mkQ_surjective t
    change evalC U n (a • c.val) z.val = a • evalC U n c.val z.val
    rw [map_smul,LinearMap.smul_apply]

theorem factorC {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (g : complexDual V) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ k : complexDual W, k.comp f = g := by
  let r := ((LinearMap.ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨k,hk⟩ := r.exists_extend
  refine ⟨k,?_⟩
  ext v
  have e := DFunLike.congr_fun hk (f.rangeRestrict v)
  change k (f v) = (LinearMap.ker f).liftQ g h
    (f.quotKerEquivRange.symm ⟨f v,_⟩) at e
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at e
  exact e

variable (C : FreeCover Γ U)
theorem goodC (x : closed U n) :
    C.resolutionC.IsClosedInvariant₂ n (C.upC n x.val) := by
  refine ⟨(C.fixedC _).2 ⟨x.val,rfl⟩,?_⟩
  rw [C.chainC]
  change C.upC _ (diff U n x.val) = 0
  rw [show diff U n x.val = 0 from x.property,map_zero]

def groupClass (n : ℕ) : closed U n →ₗ[ℂ] groupCohomology C.resolutionC.M n :=
  classMap C.resolutionC ((C.upC n).comp (closed U n).subtype) (goodC C)

theorem class_surj (n : ℕ) : Function.Surjective (groupClass C n) := by
  intro y
  obtain ⟨v,⟨hv,hd⟩,he⟩ := cl_surj n C.resolutionC y
  obtain ⟨x,rfl⟩ := (C.fixedC v).1 hv
  rw [C.chainC] at hd
  exact ⟨⟨x,C.upC_inj _ (hd.trans (map_zero _).symm)⟩,he⟩

theorem equal_kernel (n : ℕ) :
    LinearMap.ker (groupClass C n) = LinearMap.ker (restrictC U n) := by
  ext c
  constructor
  · intro hc
    have h := LinearMap.mem_ker.mp hc
    cases n with
    | zero =>
      have hz := cl_zero C.resolutionC _ (goodC C c) h
      have e : c = 0 := Subtype.ext (C.upC_inj 0 (hz.trans (map_zero _).symm))
      rw [e]; exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨v,hv,he⟩ := (cl_ker n C.resolutionC _ (goodC C c)).mp h
      obtain ⟨b,rfl⟩ := (C.fixedC v).1 hv
      rw [C.chainC] at he
      have e : diff U n b = c.val := C.upC_inj _ he
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext; intro t
      obtain ⟨z,rfl⟩ := (bd U _).mkQ_surjective t
      change evalC U _ c.val z.val = 0
      rw [← e,mateC,LinearMap.comp_apply,show face U n z.val = 0 from z.property,map_zero]
  · intro hc
    have h : Z U n ≤ LinearMap.ker (evalC U n c.val) := by
      intro z hz
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hc) ((bd U n).mkQ ⟨z,hz⟩)
    cases n with
    | zero =>
      have hz : evalC U 0 c.val = 0 := LinearMap.ext fun z => h (Submodule.mem_top)
      have e : c = 0 := Subtype.ext ((evalC U 0).injective (hz.trans (map_zero _).symm))
      rw [e]; exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨k,hk⟩ := factorC (face U n) (evalC U _ c.val) h
      let b := (evalC U n).symm k
      have e : diff U n b = c.val := by
        apply (evalC U _).injective
        rw [mateC,show evalC U n b = k from (evalC U n).apply_symm_apply _,hk]
      apply (cl_ker n C.resolutionC _ (goodC C c)).mpr
      exact ⟨C.upC n b,(C.fixedC _).2 ⟨b,rfl⟩,
        (C.chainC b).trans (congrArg (C.upC _) e)⟩

def fromGroup (n : ℕ) : (groupCohomology C.resolutionC.M n : Type) →ₗ[ℂ]
    complexDual (H U n) :=
  ((LinearMap.ker (groupClass C n)).liftQ (restrictC U n) (equal_kernel C n).le).comp
    ((groupClass C n).quotKerEquivOfSurjective (class_surj C n)).symm.toLinearMap

theorem fromGroup_class (c : closed U n) :
    fromGroup C n (groupClass C n c) = restrictC U n c := by
  let e := (groupClass C n).quotKerEquivOfSurjective (class_surj C n)
  have eq : e ((LinearMap.ker (groupClass C n)).mkQ c) = groupClass C n c := rfl
  unfold fromGroup
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,← eq]
  rw [show e.symm (e ((LinearMap.ker (groupClass C n)).mkQ c)) = _ from
    e.symm_apply_apply ((LinearMap.ker (groupClass C n)).mkQ c)]
  rfl

theorem faithful (n : ℕ) : Function.Injective (fromGroup C n) := by
  apply (injective_iff_map_eq_zero _).2
  intro y
  obtain ⟨c,rfl⟩ := class_surj C n y
  rw [fromGroup_class,← LinearMap.mem_ker,← LinearMap.mem_ker, equal_kernel C n]
  exact id
end Period
end JSP1038
