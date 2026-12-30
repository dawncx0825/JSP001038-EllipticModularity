import JSP1038.Colimit

/-! Passage from compatible finite-level realizations to the full action.
The good levels can be any cofinal collection, for example all neat levels. -/
noncomputable section
namespace JSP1038
open NumberField NumberField.InfinitePlace
set_option maxHeartbeats 620000
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (Gf K) V)

def invariants (U : Level K) : Submodule ℂ V where
  carrier := {x | ∀ g ∈ U.val, π g x = x}
  zero_mem' := by intro g _; exact map_zero _
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro c x hx g hg
    rw [map_smul,hx g hg]

variable {π} {U L : Level K} {n : ℕ}

def refineVector (h : L.val ≤ U.val) (x : invariants π U) : invariants π L :=
  ⟨x.val,fun u hu => x.property u (h hu)⟩

def shiftVector (g : Gf K) (a : Fits U L g) (x : invariants π U) : invariants π L :=
  ⟨π g x.val,by
    intro u hu
    have e := x.property _ (a u hu)
    calc
      π u (π g x.val) = π g (π (g⁻¹ * u * g) x.val) := by
        change (π u * π g) x.val = (π g * π (g⁻¹ * u * g)) x.val
        rw [← map_mul, ← map_mul, ← mul_assoc g, ← mul_assoc g, mul_inv_cancel, one_mul]
      _ = π g x.val := congrArg (π g) e⟩

/-- An input *at finite levels*. Neither a map to a direct limit nor a statement
about the group algebra is among the assumptions. -/
structure LevelClasses (π : Representation ℂ (Gf K) V) (n : ℕ) where
  good : Level K → Prop
  cofinal : ∀ U : Level K, ∃ L, good L ∧ L.val ≤ U.val
  smooth : ∀ x : V, ∃ U, x ∈ invariants π U
  cls : ∀ U, good U → invariants π U →ₗ[ℂ] HC U n
  detect : ∀ U h x, cls U h x = 0 → x = 0
  natural : ∀ U L hu hl g (a : Fits U L g) x,
    changeLevel n g a (cls U hu x) = cls L hl (shiftVector g a x)

namespace LevelClasses
variable (D : LevelClasses π n)

theorem refine (hu : D.good U) (hl : D.good L) (h : L.val ≤ U.val)
    (x : invariants π U) :
    changeLevel n 1 (fits_one h) (D.cls U hu x) = D.cls L hl (refineVector h x) := by
  rw [D.natural _ _ hu hl]
  apply congrArg
  apply Subtype.ext
  change π 1 x.val = x.val
  rw [map_one]; rfl

theorem covers (x : V) : ∃ U, D.good U ∧ x ∈ invariants π U := by
  obtain ⟨U,hx⟩ := D.smooth x
  obtain ⟨L,hl,h⟩ := D.cofinal U
  exact ⟨L,hl,fun u hu => hx u (h hu)⟩

def image (x : V) : Degree K n :=
  includeAt (D.covers x).choose n
    (D.cls _ (D.covers x).choose_spec.1 ⟨x,(D.covers x).choose_spec.2⟩)

theorem at_level (hu : D.good U) (x : invariants π U) :
    D.image x.val = includeAt U n (D.cls U hu x) := by
  obtain ⟨W,ha,hb⟩ := refine_two (D.covers x.val).choose U
  obtain ⟨L,hl,h⟩ := D.cofinal W
  unfold image
  rw [← include_refine (le_trans h ha), ← include_refine (le_trans h hb),
      D.refine _ hl (le_trans h ha), D.refine _ hl (le_trans h hb)]
  rfl

def linear : V →ₗ[ℂ] Degree K n where
  toFun := D.image
  map_add' := by
    intro x y
    obtain ⟨U,_,hx⟩ := D.covers x
    obtain ⟨W,_,hy⟩ := D.covers y
    obtain ⟨A,a,b⟩ := refine_two U W
    obtain ⟨L,hl,h⟩ := D.cofinal A
    let u : invariants π L := ⟨x,fun g hg => hx g (a (h hg))⟩
    let v : invariants π L := ⟨y,fun g hg => hy g (b (h hg))⟩
    calc
      _ = _ := D.at_level hl (u+v)
      _ = _ := by rw [map_add,map_add,← D.at_level,← D.at_level]
  map_smul' := by
    intro c x
    obtain ⟨U,hu,hx⟩ := D.covers x
    let u : invariants π U := ⟨x,hx⟩
    calc
      _ = _ := D.at_level hu (c • u)
      _ = _ := by rw [map_smul,map_smul,← D.at_level]; rfl

theorem injective : Function.Injective D.linear := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨U,hu,hxU⟩ := D.covers x
  change D.image x = 0 at hx
  have hz := (D.at_level hu ⟨x,hxU⟩).symm.trans hx
  obtain ⟨W,hW,hzW⟩ := (include_zero_iff _).1 hz
  obtain ⟨L,hl,h⟩ := D.cofinal W
  have z := congrArg (changeLevel n 1 (fits_one h)) hzW
  rw [map_zero,changeLevel_mul _ _ (fits_one (le_trans h hW)) (one_mul _),
    D.refine hu hl (le_trans h hW)] at z
  exact congrArg Subtype.val (D.detect L hl _ z)

theorem equivariant (g : Gf K) (x : V) :
    D.linear (π g x) = degreeAction K n g (D.linear x) := by
  obtain ⟨U,hu,hx⟩ := D.covers x
  obtain ⟨W,a⟩ := fits_exists U g
  obtain ⟨L,hl,h⟩ := D.cofinal W
  let u : invariants π U := ⟨x,hx⟩
  change D.image (π g u.val) = actDegree n g (D.image u.val)
  rw [D.at_level hu u,actDegree_at g (a.restrict h),D.natural U L hu hl]
  exact D.at_level hl (shiftVector g (a.restrict h) u)

end LevelClasses

abbrev bottomDegree (K : Type) [Field K] [NumberField K] :=
  nrRealPlaces K + nrComplexPlaces K

def OccursInDegree (π : Representation ℂ (Gf K) V) (n : ℕ) : Prop :=
  ∃ j : V →ₗ[ℂ] Degree K n, Function.Injective j ∧
    ∀ g x, j (π g x) = degreeAction K n g (j x)

theorem occurs_in_degree (D : LevelClasses π n) : OccursInDegree π n :=
  ⟨D.linear,D.injective,D.equivariant⟩
end JSP1038
