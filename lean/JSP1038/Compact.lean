import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Basic

/-! Compact-picture multiplicity calculations, before taking any quotients.
The torus weights and the half-turn action on the tangent representation
are explicit inputs, not conclusions about an unspecified local parameter. -/
noncomputable section
namespace JSP1038.Compact
open MeasureTheory
variable {G T W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
set_option maxHeartbeats 950000

/-- A linear map from the test representation to right translates of functions. -/
def maps (ρ : Representation ℂ G W) : Submodule ℂ (G → W →ₗ[ℂ] ℂ) where
  carrier := {f | ∀ g h v, f (g*h) v = f g (ρ h v)}
  zero_mem' := by intro _ _ _; rfl
  add_mem' {f l} hf hl := by
    intro g h v
    simp only [Pi.add_apply,LinearMap.add_apply,hf g h v,hl g h v]
  smul_mem' a f hf := by
    intro g h v
    simp only [Pi.smul_apply,LinearMap.smul_apply,hf g h v]

variable {ρ : Representation ℂ G W}

theorem at_one (f : maps ρ) (g : G) (v : W) : f.val g v = f.val 1 (ρ g v) := by
  simpa only [one_mul] using f.property 1 g v

def evaluation (ρ : Representation ℂ G W) : maps ρ ≃ₗ[ℂ] (W →ₗ[ℂ] ℂ) where
  toFun f := f.val 1
  invFun L := ⟨fun g => L.comp (ρ g),by
    intro g h v
    simp only [map_mul,LinearMap.comp_apply,Module.End.mul_apply]⟩
  left_inv f := by
    apply Subtype.ext; funext g; apply LinearMap.ext; intro v
    exact (at_one f g v).symm
  right_inv L := by ext v; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section RealPlace
variable [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  [Measure.IsMulRightInvariant μ]

def meanZero (f : maps ρ) : Prop := ∀ v, (∫ g, f.val g v ∂μ) = 0

theorem real_one (h : ∃ j, ∀ v, ρ j v = -v) (f : maps ρ) : meanZero μ f := by
  obtain ⟨j,hj⟩ := h
  intro v
  have e := integral_mul_right_eq_self (μ := μ) (fun g => f.val g v) j
  have he : ∀ g, f.val (g*j) v = -f.val g v := fun g =>
    (f.property g j v).trans (by rw [hj,map_neg])
  simp only [he,integral_neg] at e
  exact neg_eq_self.mp e

omit [MeasurableMul G] [Measure.IsMulRightInvariant μ] in
theorem real_zero [IsProbabilityMeasure μ] (h : ∀ g v, ρ g v = v) (f : maps ρ)
    (hf : meanZero μ f) : f = 0 := by
  apply (evaluation ρ).injective
  rw [map_zero]
  apply LinearMap.ext; intro v
  have e := hf v
  have c : (fun g => f.val g v) = fun _ => f.val 1 v := funext fun g =>
    (at_one f g v).trans (by rw [h])
  rw [c,integral_const] at e
  simpa using! e

/-- The tangent has two coordinates, and a rotation by π/2 acts by -1. -/
def twoLines (σ : Representation ℂ G (Bool → ℂ)) :
    maps σ ≃ₗ[ℂ] (Bool → ℂ) :=
  (evaluation σ).trans ((Pi.basisFun ℂ Bool).constr ℂ).symm

end RealPlace

section ComplexPlace
variable (δ : T → G) (χ : T → ℂ)

def induced (ρ : Representation ℂ G W) : Submodule ℂ (maps ρ) where
  carrier := {f | ∀ t g v, f.val (δ t * g) v = χ t * f.val g v}
  zero_mem' := by intro t g v; change (0 : ℂ) = _ * 0; rw [mul_zero]
  add_mem' {f l} hf hl := by
    intro t g v
    simp only [Submodule.coe_add,Pi.add_apply,LinearMap.add_apply,hf t g v,hl t g v,mul_add]
  smul_mem' a f hf := by
    intro t g v
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,LinearMap.smul_apply,hf t g v,
      smul_eq_mul,mul_left_comm a]

theorem reciprocity (f : maps ρ) :
    f ∈ induced δ χ ρ ↔ ∀ t v, f.val 1 (ρ (δ t) v) = χ t * f.val 1 v := by
  constructor
  · intro h t v
    rw [← at_one]
    simpa only [mul_one] using h t 1 v
  · intro h t g v
    rw [at_one,map_mul,Module.End.mul_apply,h,← at_one]

theorem complex_zero (h : ∀ g v, ρ g v = v) (hne : ∃ t, χ t ≠ 1)
    (f : induced δ χ ρ) : f = 0 := by
  obtain ⟨t,ht⟩ := hne
  apply Subtype.ext
  apply (evaluation ρ).injective
  rw [Submodule.coe_zero,map_zero]
  apply LinearMap.ext; intro v
  have e := (reciprocity δ χ f.val).mp f.property t v
  rw [h] at e
  exact (mul_eq_zero.mp (show (χ t - 1) * f.val.val 1 v = 0 by
    rw [sub_mul,one_mul,← e,sub_self])).resolve_left (sub_ne_zero.mpr ht)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (σ : Representation ℂ G (ι → ℂ)) (a : ι) (ω : T → ι → ℂ)

def value : induced δ χ σ →ₗ[ℂ] ℂ where
  toFun f := f.val.val 1 (Pi.single a 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem multiplicity
    (diag : ∀ t v i, σ (δ t) v i = ω t i * v i)
    (matchA : ∀ t, ω t a = χ t) (sep : ∀ i, i ≠ a → ∃ t, ω t i ≠ χ t) :
    Function.Bijective (value δ χ σ a) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro f hf
    apply Subtype.ext
    apply (evaluation σ).injective
    rw [Submodule.coe_zero,map_zero]
    apply (Pi.basisFun ℂ ι).ext
    intro i
    rw [Pi.basisFun_apply]
    by_cases hi : i = a
    · subst i; exact hf
    obtain ⟨t,ht⟩ := sep i hi
    have e := (reciprocity δ χ f.val).mp f.property t (Pi.single i 1)
    have ed : σ (δ t) (Pi.single i 1) = ω t i • (Pi.single i 1 : ι → ℂ) := by
      funext j
      rw [diag]
      by_cases h : j = i <;> simp [h]
    rw [ed,map_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp (show (ω t i - χ t) * f.val.val 1 (Pi.single i 1) = 0 by
      rw [sub_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr ht)
  · intro z
    let f := (evaluation σ).symm (z • LinearMap.proj a)
    have e : f.val 1 = z • (LinearMap.proj a : (ι → ℂ) →ₗ[ℂ] ℂ) :=
      (evaluation σ).apply_symm_apply _
    have h : f ∈ induced δ χ σ := by
      apply (reciprocity δ χ f).mpr
      intro t v
      simp [e,diag,matchA,mul_left_comm z]
    refine ⟨⟨f,h⟩,?_⟩
    change f.val 1 (Pi.single a 1) = z
    simp [e]
def adjointWeight (t : T) (i : Option Bool) : ℂ :=
  match i with
  | none => 1
  | some false => χ t
  | some true => (χ t)⁻¹

variable (τ : Representation ℂ G (Option Bool → ℂ))

def oneLine (diag : ∀ t v i, τ (δ t) v i = adjointWeight χ t i * v i)
    (reg : ∃ t, χ t ≠ 0 ∧ χ t * χ t ≠ 1) : induced δ χ τ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective _ (multiplicity δ χ τ (some false) (adjointWeight χ) diag
    (fun _ => rfl) (by
      obtain ⟨t,hz,ht⟩ := reg
      rintro (_|(_|_)) hi
      · refine ⟨t,?_⟩
        change 1 ≠ χ t
        intro e
        exact ht (by rw [← e,mul_one])
      · exact False.elim (hi rfl)
      · refine ⟨t,?_⟩
        change (χ t)⁻¹ ≠ χ t
        intro e
        apply ht
        calc
          χ t * χ t = (χ t)⁻¹ * χ t := congrArg (fun z => z * χ t) e.symm
          _ = 1 := inv_mul_cancel₀ hz))
end ComplexPlace
end JSP1038.Compact
