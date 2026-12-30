import JSP1038.Resolution
import JSP1038.Realization

/-! Compare the actual rational singular cochain model to gln's acyclic
resolution, without identifying complex singular cochains with a tensor product. -/
noncomputable section
namespace JSP1038
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
open scoped TensorProduct
set_option maxHeartbeats 950000
variable {K : Type} [Field K] [NumberField K] {Γ : Type} [Group Γ]
variable {U L : Level K} {n : ℕ}

/-- The geometric data needed at one level. The intended complex is the
singular cochain complex upstairs, with the action of GL₂(K). -/
structure CoverModel (Γ : Type) [Group Γ] (U : Level K) where
  R : AcyclicResolution₂ ℚ Γ
  up : ∀ n, Cochain U n →ₗ[ℚ] R.X n
  inj : ∀ n, Function.Injective (up n)
  fixed : ∀ n v, (∀ γ, (R.X n).ρ γ v = v) ↔ v ∈ Set.range (up n)
  chain : ∀ n x, (R.d n).hom (up n x) = up (n+1) (deltaQ U n x)

namespace CoverModel
variable (A : CoverModel Γ U) (B : CoverModel Γ L)

theorem inv (x : Cochain U n) : ∀ γ, (A.R.X n).ρ γ (A.up n x) = A.up n x :=
  (A.fixed _ _).2 ⟨x,rfl⟩

theorem good (x : cocycles U n) : A.R.IsClosedInvariant₂ n (A.up n x.val) := by
  refine ⟨A.inv x.val, ?_⟩
  rw [A.chain,show deltaQ U n x.val = 0 from x.property,map_zero]

def onCycles (n : ℕ) : cocycles U n →ₗ[ℚ] groupCohomology A.R.M n where
  toFun x := AcyclicResolution₂.cl n A.R (A.up n x.val)
  map_add' x y := by
    change AcyclicResolution₂.cl n A.R (A.up n (x.val + y.val)) = _
    simpa only [map_add,one_smul] using
      cl_lin n A.R _ _ (1 : ℚ) (A.good x) (A.good y)
  map_smul' c x := by
    have h0 : AcyclicResolution₂.cl n A.R (A.up n (0 : Cochain U n)) = 0 := by
      have h := cl_lin n A.R _ _ (1 : ℚ) (A.good 0) (A.good 0)
      change AcyclicResolution₂.cl n A.R (A.up n (0 : Cochain U n)) = _
      simp only [Submodule.coe_zero,map_zero,one_smul,add_zero] at h ⊢
      exact (add_left_cancel (h.symm.trans (add_zero _).symm))
    rw [map_zero] at h0
    change AcyclicResolution₂.cl n A.R (A.up n (c • x.val)) = c • _
    simpa only [Submodule.coe_zero, h0, map_smul, map_zero, add_zero] using
      cl_lin n A.R _ _ c (A.good x) (A.good (0 : cocycles U n))

theorem cycles_kernel (x : cocycles U n) :
    A.onCycles n x = 0 ↔ x ∈ boundaries U n := by
  cases n with
  | zero =>
    rw [boundaries, Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h => h.symm ▸ map_zero _⟩
    apply Subtype.ext
    apply A.inj 0
    rw [Submodule.coe_zero,map_zero]
    exact cl_zero A.R _ (A.good x) h
  | succ k =>
    refine (cl_ker k A.R _ (A.good x)).trans ?_
    constructor
    · rintro ⟨v,hv,he⟩
      obtain ⟨b,rfl⟩ := (A.fixed k v).1 hv
      rw [A.chain] at he
      exact ⟨b,Subtype.ext (A.inj _ he)⟩
    · rintro ⟨b,hb⟩
      refine ⟨A.up k b,A.inv b,?_⟩
      rw [A.chain]
      exact congrArg (A.up (k+1)) (congrArg Subtype.val hb)

theorem cycles_surj (n : ℕ) : Function.Surjective (A.onCycles n) := by
  intro y
  obtain ⟨v,⟨hv,hd⟩,he⟩ := cl_surj n A.R y
  obtain ⟨x,rfl⟩ := (A.fixed n v).1 hv
  rw [A.chain] at hd
  exact ⟨⟨x,A.inj _ (hd.trans (map_zero _).symm)⟩,he⟩

def comparison (n : ℕ) : HQ U n ≃ₗ[ℚ] groupCohomology A.R.M n := by
  have e : boundaries U n = LinearMap.ker (A.onCycles n) :=
    Submodule.ext fun x => (A.cycles_kernel x).symm
  exact (Submodule.quotEquivOfEq _ _ e).trans
    ((A.onCycles n).quotKerEquivOfSurjective (A.cycles_surj n))

theorem comparison_mk (x : cocycles U n) :
    A.comparison n ((boundaries U n).mkQ x) = AcyclicResolution₂.cl n A.R (A.up n x.val) :=
  rfl

/-- Verification is required on cochains upstairs. There is no naturality
assumption on cohomology. -/
structure Above (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) where
  F : AcyclicResolution₂.Mor A.R B.R
  pull : ∀ n (x : Cochain U n), (F.f n).hom (A.up n x) = B.up n (pullC p x)

variable {A B} {p : TopCat.of (Y L) ⟶ TopCat.of (Y U)}
theorem comparison_natural (f : Above A B p) (x : HQ U n) :
    B.comparison n (hPull n p x) =
      groupCohomology.map (.id Γ) f.F.fM n (A.comparison n x) := by
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective (boundaries U n) x
  have h := cl_nat n A.R B.R f.F _ (A.good z)
  rw [f.pull] at h
  exact h

abbrev groupStage (A : CoverModel Γ U) (n : ℕ) :=
  ℂ ⊗[ℚ] (groupCohomology A.R.M n : Type)

def iso (A : CoverModel Γ U) (n : ℕ) : HC U n ≃ₗ[ℂ] A.groupStage n :=
  (A.comparison n).baseChange ℚ ℂ _ _

def Above.mapC (f : Above A B p) (n : ℕ) : A.groupStage n →ₗ[ℂ] B.groupStage n :=
  (groupCohomology.map (.id Γ) f.F.fM n).hom.baseChange ℂ

theorem naturalC (g : Gf K) (a : Fits U L g) (f : Above A B (rightMap g a))
    (x : HC U n) :
    B.iso n (changeLevel n g a x) = f.mapC n (A.iso n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul z y =>
    change z ⊗ₜ[ℚ] (B.comparison n (hPull n (rightMap g a) y)) =
      z ⊗ₜ[ℚ] (groupCohomology.map (.id Γ) f.F.fM n (A.comparison n y))
    rw [comparison_natural f]

end CoverModel
end JSP1038
