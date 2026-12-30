import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Algebra.FreeAlgebra

/-!
Proofs from the anonymous authors of constantterm/gln, Apache 2.0.
Revision 9924a353b78b2920c20fdf585ae0e302d6206451, Results/AllFields/RestrictedTensorProducts.
External imports reduced, algebraic declarations collected in a local namespace.
See SOURCES.md, GLN-LICENSE and ../logs/check_flath.py for exact source ranges.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Filter Matrix PiTensorProduct Module
open scoped TensorProduct Classical
noncomputable section
namespace JSP1038.Flath

-- Statement.lean, lines 16–21
section
def restricted {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (e : ∀ i, Y i) : Submodule ℂ (⨂[ℂ] i, Y i) :=
  Submodule.span ℂ {t | ∃ y, (∀ᶠ i in cofinite, y i = e i) ∧ t = PiTensorProduct.tprod ℂ y}

def Universal : Prop := ∀ (ι Z : Type) (Y : ι → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] [AddCommGroup Z] [Module ℂ Z]
  (e : ∀ i, Y i) (m : (∀ i, Y i) → Z), (∀ y, (∀ᶠ i in cofinite, y i = e i) → ∀ i, IsLinearMap ℂ fun a => m (Function.update y i a)) →
  ∃! L : restricted e →ₗ[ℂ] Z, ∀ y (t : restricted e), (∀ᶠ i in cofinite, y i = e i) → t.1 = PiTensorProduct.tprod ℂ y → L t = m y
end

-- Steps.lean, lines 14–45
section
section
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
def Simple (a : O → End ℂ X) : Prop := Nontrivial X ∧ ∀ U : Submodule ℂ X, (∀ o, ∀ x ∈ U, a o x ∈ U) → U = ⊥ ∨ U = ⊤
def IsEquivariant₂ (b : O → End ℂ Y) (a : O → End ℂ X) (f : Y →ₗ[ℂ] X) : Prop := ∀ o y, f (b o y) = a o (f y)
def Schur (b : O → End ℂ Y) : Prop := ∀ f, IsEquivariant₂ b b f → ∃ c : ℂ, ∀ y, f y = c • y
def Occurs (b : O → End ℂ Y) (a : O → End ℂ X) : Prop := ∃ f, f ≠ 0 ∧ IsEquivariant₂ b a f
def Joint {ι : Type} {O : ι → Type} (a : ∀ i, O i → End ℂ X) : Prop :=
  (∀ i j, i ≠ j → ∀ o o', Commute (a i o) (a j o')) ∧ Simple fun p : Σ i, O i => a p.1 p.2
abbrev Subquotient₂ (W V : Submodule ℂ X) := V ⧸ W.submoduleOf V
def Induces (W V : Submodule ℂ X) (D : O → X → X) (A : O → End ℂ (Subquotient₂ W V)) : Prop :=
  ∀ o (f : V), ∃ h : D o f.1 ∈ V, A o (Submodule.mkQ _ f) = Submodule.mkQ _ ⟨D o f.1, h⟩
end
def AllOne (P : ∀ (O Y : Type) [AddCommGroup Y] [Module ℂ Y], (O → End ℂ Y) → Prop) : Prop :=
  ∀ (O Y : Type) [AddCommGroup Y] [Module ℂ Y] b, P O Y b
def AllFam (P : ∀ (ι X : Type) (O Y : ι → Type) [AddCommGroup X] [Module ℂ X] [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)],
    (∀ i, O i → End ℂ X) → (∀ i, O i → End ℂ (Y i)) → (∀ i, Y i) → Prop) : Prop :=
  ∀ (ι X : Type) (O Y : ι → Type) [AddCommGroup X] [Module ℂ X] [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] a b e,
    Joint a → (∀ i, Simple (b i) ∧ Schur (b i)) → P ι X O Y a b e
def Density : Prop := AllOne fun O Y _ _ b => Simple b → Schur b → ∀ (s : Finset Y) (f : End ℂ Y),
  ∃ α : FreeAlgebra ℂ O, ∀ y ∈ s, FreeAlgebra.lift ℂ b α y = f y
def DixmierSchurLemma : Prop := AllOne fun _ Y _ _ b => Simple b → Module.rank ℂ Y ≤ Cardinal.aleph0 → Schur b
def Isotypic : Prop := ∀ (ι X Y : Type) (O : ι → Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (a : ∀ i, O i → End ℂ X) (i : ι) (b : O i → End ℂ Y), Joint a → Simple b → Occurs b (a i) →
  ∃ (J : Type) (E : X ≃ₗ[ℂ] (J →₀ Y)), ∀ o x j, E (a i o x) j = b o (E x j)
def PureVector : Prop := AllFam fun _ X O Y _ _ _ _ a b e => (∀ i, Occurs (b i) (a i)) → ∀ K : ∀ i, Set (O i),
  (∀ᶠ i in cofinite, ∀ y, (∀ k ∈ K i, b i k y = y) → ∃ c : ℂ, y = c • e i) → (∀ x, ∀ᶠ i in cofinite, ∀ k ∈ K i, a i k x = x) →
  ∃ (x : X) (e' : ∀ i, Y i), x ≠ 0 ∧ (∀ᶠ i in cofinite, e' i = e i) ∧ ∀ i, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e' i) = x
def Build : Prop := AllFam fun _ X _ Y _ _ _ _ a b e => ∀ x : X, x ≠ 0 → (∀ i, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x) →
  ∃ m : MultilinearMap ℂ Y X, m e = x ∧ ∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y)
def Bijective : Prop := AllFam fun _ X _ Y _ _ _ _ a b e => ∀ m : MultilinearMap ℂ Y X, m e ≠ 0 →
  (∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y)) →
  (restricted e).map (lift m) = ⊤ ∧ ∀ t ∈ restricted e, lift m t = 0 → t = 0
end

-- Steps.lean, lines 106–107
section
def AsPure : Prop := Density → Isotypic → PureVector
def AsBijective : Prop := Density → Bijective
end

-- UniversalProperty.lean, lines 13–43
section
theorem universal : Universal := by
  intro ι Z Y _ _ _ _ e m hm
  have key : ∀ (y : ∀ i, Y i) i a, (∀ᶠ j in cofinite, Function.update y i a j = e j) ↔ ∀ᶠ j in cofinite, y j = e j := fun y i a =>
    eventually_congr ((eventually_cofinite_ne i).mono fun j h => by rw [Function.update_of_ne h])
  let M : MultilinearMap ℂ Y Z :=
    { toFun := fun y => if ∀ᶠ j in cofinite, y j = e j then m y else 0
      map_update_add' := by
        intro inst y i a b
        obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
        by_cases h : ∀ᶠ j in cofinite, y j = e j
        · rw [ite_eq_left ((key y i _).2 h), ite_eq_left ((key y i _).2 h), ite_eq_left ((key y i _).2 h)]
          exact (hm y h i).map_add a b
        · rw [ite_eq_right (mt (key y i _).1 h), ite_eq_right (mt (key y i _).1 h), ite_eq_right (mt (key y i _).1 h), add_zero]
      map_update_smul' := by
        intro inst y i c a
        obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
        by_cases h : ∀ᶠ j in cofinite, y j = e j
        · rw [ite_eq_left ((key y i _).2 h), ite_eq_left ((key y i _).2 h)]
          exact (hm y h i).map_smul c a
        · rw [ite_eq_right (mt (key y i _).1 h), ite_eq_right (mt (key y i _).1 h), smul_zero] }
  have ex : ∀ y (t : restricted e), (∀ᶠ i in cofinite, y i = e i) → t.1 = PiTensorProduct.tprod ℂ y →
      (PiTensorProduct.lift M ∘ₗ (restricted e).subtype) t = m y := fun y t h ht => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ht, PiTensorProduct.lift.tprod]
    exact ite_eq_left h
  refine ⟨_, ex, fun L hL => LinearMap.ext fun ⟨t, ht⟩ => ?_⟩
  generalize PiTensorProduct.lift M ∘ₗ (restricted e).subtype = L' at ex
  induction ht using Submodule.span_induction with
  | mem t h => obtain ⟨y, a, b⟩ := h; exact (hL y _ a b).trans (ex y _ a b).symm
  | zero => exact L.map_zero.trans L'.map_zero.symm
  | add s t hs ht a b => exact (L.map_add ⟨s, hs⟩ ⟨t, ht⟩).trans ((congrArg₂ (· + ·) a b).trans (L'.map_add ⟨s, hs⟩ ⟨t, ht⟩).symm)
  | smul c t ht a => exact (L.map_smul c ⟨t, ht⟩).trans ((congrArg (c • ·) a).trans (L'.map_smul c ⟨t, ht⟩).symm)
end

-- IsotypicModules.lean, lines 14–161
section
namespace IsotypicModules
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem eqv_lift {b : O → End ℂ Y} {a : O → End ℂ X} {f : Y →ₗ[ℂ] X} (hf : IsEquivariant₂ b a f) (α : FreeAlgebra ℂ O) (y : Y) :
    f (FreeAlgebra.lift ℂ b α y) = FreeAlgebra.lift ℂ a α (f y) := by
  induction α using FreeAlgebra.induction generalizing y with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 o => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact hf o y
  | mul α β h1 h2 => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
  | add α β h1 h2 => rw [map_add, map_add (FreeAlgebra.lift ℂ a), LinearMap.add_apply, LinearMap.add_apply, map_add, h1, h2]

def Acts (b : O → End ℂ Y) [Module (FreeAlgebra ℂ O) Y] : Prop := ∀ (α : FreeAlgebra ℂ O) (y : Y), α • y = FreeAlgebra.lift ℂ b α y

theorem exists_acts (b : O → End ℂ Y) : ∃ _ : Module (FreeAlgebra ℂ O) Y, Acts b :=
  ⟨Module.compHom Y (FreeAlgebra.lift ℂ b).toRingHom, fun _ _ => rfl⟩

variable [Module (FreeAlgebra ℂ O) Y] {b : O → End ℂ Y}

theorem Acts.tower (h : Acts b) : IsScalarTower ℂ (FreeAlgebra ℂ O) Y :=
  ⟨fun c α y => by rw [h (c • α), h α, map_smul, LinearMap.smul_apply]⟩

theorem Acts.gen (h : Acts b) (o : O) (y : Y) : FreeAlgebra.ι ℂ o • y = b o y := by rw [h, FreeAlgebra.lift_ι_apply]

theorem Acts.simple (h : Acts b) (hb : Simple b) : IsSimpleModule (FreeAlgebra ℂ O) Y := by
  have := h.tower
  have := hb.1
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  have := hb.2 (N.restrictScalars ℂ) fun o y hy => by
    rw [← h.gen]; exact N.smul_mem _ hy
  rwa [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at this

def up [Module (FreeAlgebra ℂ O) X] {a : O → End ℂ X} (hb : Acts b) (ha : Acts a) (f : Y →ₗ[ℂ] X) (hf : IsEquivariant₂ b a f) :
    Y →ₗ[FreeAlgebra ℂ O] X where
  toFun := f
  map_add' := f.map_add
  map_smul' α y := by rw [RingHom.id_apply, hb, ha, eqv_lift hf]
end IsotypicModules
open IsotypicModules

theorem density : Density := by
  intro O Y _ _ b hb hs s f
  obtain ⟨_, h⟩ := exists_acts b
  have := h.tower
  have := h.simple hb
  let F : End (End (FreeAlgebra ℂ O) Y) Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g y => by
        obtain ⟨c, hc⟩ := hs (g.restrictScalars ℂ) fun o z => by
          rw [← h.gen, ← h.gen]; exact g.map_smul _ _
        have hc' : ∀ z, g z = c • z := hc
        change f (g y) = g (f y)
        rw [hc', hc', map_smul] }
  obtain ⟨α, hα⟩ := jacobson_density F s
  exact ⟨α, fun y hy => (h α y).symm.trans (hα y hy).symm⟩

open Polynomial in
theorem dixmier : DixmierSchurLemma := by
  classical
  intro O V _ _ b hi hr T hT
  by_contra hc0
  have hc : ∀ c : ℂ, (T - c • 1 : End ℂ V) ≠ 0 := fun c h => hc0 ⟨c, fun y => by
    have := LinearMap.congr_fun (sub_eq_zero.1 h) y
    simpa using this⟩
  have := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have cm : ∀ (c : ℂ) o y, (T - c • 1 : End ℂ V) (b o y) = b o ((T - c • 1 : End ℂ V) y) := fun c o y => by
    simp [hT o y]
  have inj : ∀ c : ℂ, Function.Injective (T - c • 1 : End ℂ V) := fun c => by
    rcases hi.2 (LinearMap.ker (T - c • 1 : End ℂ V)) (fun o y hy => by
      rw [LinearMap.mem_ker] at hy ⊢; rw [cm, hy, map_zero]) with h | h
    · exact LinearMap.ker_eq_bot.1 h
    · exact absurd (LinearMap.ker_eq_top.1 h) (hc c)
  have sur : ∀ c : ℂ, Function.Surjective (T - c • 1 : End ℂ V) := fun c => by
    rcases hi.2 (LinearMap.range (T - c • 1 : End ℂ V)) (fun o y hy => by
      obtain ⟨z, rfl⟩ := hy; exact ⟨_, cm c o z⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.1 h) (hc c)
    · exact LinearMap.range_eq_top.1 h
  have lin : ∀ c : ℂ, aeval (T : End ℂ V) (X - C c) = T - c • 1 := fun c => by
    simp [Algebra.algebraMap_eq_smul_one]
  have pinj : ∀ p : ℂ[X], p ≠ 0 → Function.Injective (aeval (T : End ℂ V) p) := by
    intro p
    induction h : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ k ih =>
      intro hp
      by_cases h0 : p.degree = 0
      · rw [eq_C_of_degree_eq_zero h0] at hp ⊢
        intro u v e
        simpa [Algebra.algebraMap_eq_smul_one, smul_right_inj (C_ne_zero.1 hp)] using e
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p h0
        obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hc
        have hq : q ≠ 0 := right_ne_zero_of_mul hp
        rw [map_mul, lin]
        refine (inj c).comp (ih q.natDegree ?_ q rfl hq)
        rw [← h, natDegree_mul (X_sub_C_ne_zero c) hq, natDegree_X_sub_C]; omega
  choose y hy using fun c => sur c x
  have li : LinearIndependent ℂ y := by
    refine linearIndependent_iff'.2 fun s m hm i hi => ?_
    let p : ℂ[X] := ∑ i ∈ s, C (m i) * ∏ j ∈ s.erase i, (X - C j)
    have h1 : aeval (T : End ℂ V) p x = aeval (T : End ℂ V) (∏ j ∈ s, (X - C j)) (∑ i ∈ s, m i • y i) := by
      simp only [p, map_sum, LinearMap.sum_apply, map_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← s.prod_erase_mul _ hi, map_mul, map_mul, lin, Module.End.mul_apply, Module.End.mul_apply, hy]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hm, map_zero] at h1
    have p0 : p = 0 := by
      by_contra h; exact hx (pinj p h (by rw [h1, map_zero]))
    have := congrArg (Polynomial.eval i) p0
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at this
    rw [Finset.sum_eq_single i (fun j hj hji => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, hi⟩) (sub_self i), mul_zero])
      (fun h => absurd hi h)] at this
    exact (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (Finset.ne_of_mem_erase hj).symm)
  have r := li.cardinal_le_rank.trans hr
  rw [Cardinal.mk_complex] at r
  exact absurd r (not_le.2 Cardinal.aleph0_lt_continuum)

theorem isotypic : Isotypic := by
  intro ι X Y O _ _ _ _ a i b hj hb ⟨f, f0, hf⟩
  obtain ⟨_, hY⟩ := exists_acts b
  obtain ⟨_, hX⟩ := exists_acts (a i)
  have := hY.tower
  have := hX.tower
  have := hY.simple hb
  have top : isotypicComponent (FreeAlgebra ℂ (O i)) X Y = ⊤ := by
    have := hj.2.2 ((isotypicComponent (FreeAlgebra ℂ (O i)) X Y).restrictScalars ℂ) (by
      rintro ⟨j, o⟩ x hx
      by_cases e : j = i
      · subst e
        change a j o x ∈ isotypicComponent (FreeAlgebra ℂ (O j)) X Y
        rw [← hX.gen]; exact Submodule.smul_mem _ _ hx
      · exact (up hX hX (a j o) fun o' z => LinearMap.congr_fun (hj.1 j i e o o').eq z).le_comap_isotypicComponent Y hx)
    rw [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at this
    refine this.resolve_left fun h => f0 ?_
    have inj : Function.Injective (up hY hX f hf) :=
      LinearMap.injective_of_ne_zero fun h0 => f0 (LinearMap.ext fun y => LinearMap.congr_fun h0 y)
    have le : LinearMap.range (up hY hX f hf) ≤ isotypicComponent (FreeAlgebra ℂ (O i)) X Y :=
      le_sSup ⟨(LinearEquiv.ofInjective _ inj).symm⟩
    rw [h] at le
    exact LinearMap.ext fun y => (Submodule.mem_bot _).1 (le ⟨y, rfl⟩)
  have : IsSemisimpleModule (FreeAlgebra ℂ (O i)) X :=
    IsSemisimpleModule.congr (LinearEquiv.ofTop _ top).symm
  obtain ⟨J, ⟨E⟩⟩ := (IsIsotypicOfType.of_isotypicComponent_eq_top top).linearEquiv_finsupp
  refine ⟨J, E.restrictScalars ℂ, fun o x j => ?_⟩
  change E (a i o x) j = b o (E x j)
  rw [← hX.gen, ← hY.gen, map_smul, Finsupp.smul_apply]
end

-- PureVector.lean, lines 11–101
section
namespace Pure
variable {O X Y J : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem eqv_lift {b : O → End ℂ Y} {a : O → End ℂ X} {f : Y →ₗ[ℂ] X} (hf : IsEquivariant₂ b a f) (α : FreeAlgebra ℂ O) (y : Y) :
    f (FreeAlgebra.lift ℂ b α y) = FreeAlgebra.lift ℂ a α (f y) := by
  induction α using FreeAlgebra.induction generalizing y with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 o => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact hf o y
  | mul α β h1 h2 => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
  | add α β h1 h2 => rw [map_add, map_add (FreeAlgebra.lift ℂ a), LinearMap.add_apply, LinearMap.add_apply, map_add, h1, h2]

variable {b : O → End ℂ Y} {a : O → End ℂ X} (E : X ≃ₗ[ℂ] (J →₀ Y)) (hE : ∀ o x j, E (a o x) j = b o (E x j))
include hE

theorem pure_of (x : X) (y : Y) (h : ∀ j, ∃ c : ℂ, E x j = c • y) : ∃ f, IsEquivariant₂ b a f ∧ f y = x := by
  classical
  choose c hc using h
  have s : ∀ j o z, E.symm (Finsupp.single j (b o z)) = a o (E.symm (Finsupp.single j z)) := fun j o z => E.injective (by
    ext k
    rw [hE, E.apply_symm_apply, E.apply_symm_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · rfl
    · exact (map_zero _).symm)
  refine ⟨∑ j ∈ (E x).support, c j • (E.symm.toLinearMap ∘ₗ Finsupp.lsingle j), fun o z => ?_, E.injective ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, s,
      map_sum, map_smul]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      map_sum, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_single, ← hc]
    exact Finsupp.sum_single (E x)

theorem step (hD : Density) (hb : Simple b) (hs : Schur b) (x : X) (hx : x ≠ 0) :
    ∃ α, FreeAlgebra.lift ℂ a α x ≠ 0 ∧ ∃ y f, IsEquivariant₂ b a f ∧ f y = FreeAlgebra.lift ℂ a α x := by
  classical
  obtain ⟨j₀, h₀⟩ : ∃ j, E x j ≠ 0 := by
    by_contra h
    exact hx (E.map_eq_zero_iff.1 (Finsupp.ext fun j => by_contra fun k => h ⟨j, k⟩))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ h₀
  obtain ⟨α, hα⟩ := hD O Y b hb hs ((E x).support.image (E x)) (LinearMap.smulRight l (E x j₀))
  have key : ∀ j, E (FreeAlgebra.lift ℂ a α x) j = l (E x j) • E x j₀ := fun j => by
    have h1 : E (FreeAlgebra.lift ℂ a α x) j = FreeAlgebra.lift ℂ b α (E x j) :=
      eqv_lift (f := Finsupp.lapply j ∘ₗ E.toLinearMap) (fun o z => hE o z j) α x
    rw [h1]
    by_cases h : E x j = 0
    · rw [h, map_zero, map_zero, zero_smul]
    · exact hα _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))
  refine ⟨α, fun h => h₀ ?_, E x j₀, pure_of E hE _ _ fun j => ⟨_, key j⟩⟩
  have := key j₀
  rw [h, hl, one_smul, map_zero] at this
  exact this.symm
end Pure
open JSP1038.Flath.Pure

theorem asPure : AsPure := by
  classical
  intro hD hI ι X O Y _ _ _ _ a b e hj hb ho K hK hX
  choose J E hE using fun i => hI ι X (Y i) O a i (b i) hj (hb i).1 (ho i)
  have := hj.2.1
  obtain ⟨x₀, h₀⟩ := exists_ne (0 : X)
  have ev : ∀ᶠ i in cofinite, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x₀ := by
    filter_upwards [hK, hX x₀] with i h1 h2
    exact pure_of (E i) (hE i) x₀ _ fun j => h1 _ fun k hk => by rw [← hE, h2 k hk]
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ i ∉ S, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x₀ :=
    ⟨(eventually_cofinite.1 ev).toFinset, fun i hi => by_contra fun h => hi ((Set.Finite.mem_toFinset _).2 h)⟩
  have main : ∀ T : Finset ι, T ⊆ S → ∃ x : X, x ≠ 0 ∧ (∀ i ∉ S, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x) ∧
      ∀ i ∈ T, ∃ y f, IsEquivariant₂ (b i) (a i) f ∧ f y = x := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨x₀, h₀, hS, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i T hi ih =>
      intro sub
      obtain ⟨x, hx, h1, h2⟩ := ih ((Finset.subset_insert i T).trans sub)
      obtain ⟨α, n0, hα⟩ := step (E i) (hE i) hD (hb i).1 (hb i).2 x hx
      have keep : ∀ j, j ≠ i → ∀ y, (∃ f, IsEquivariant₂ (b j) (a j) f ∧ f y = x) →
          ∃ f, IsEquivariant₂ (b j) (a j) f ∧ f y = FreeAlgebra.lift ℂ (a i) α x := by
        rintro j ji y ⟨f, hf, rfl⟩
        refine ⟨FreeAlgebra.lift ℂ (a i) α ∘ₗ f, fun o z => ?_, rfl⟩
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hf o z]
        exact (eqv_lift (f := a j o) (fun o' w => LinearMap.congr_fun (hj.1 j i ji o o').eq w) α (f z)).symm
      refine ⟨_, n0, fun j hj' => keep j (fun h => hj' (sub (Finset.mem_insert.2 (Or.inl h)))) _ (h1 j hj'), fun j hj' => ?_⟩
      by_cases h : j = i
      · subst h; exact hα
      · obtain ⟨y, hy⟩ := h2 j ((Finset.mem_insert.1 hj').resolve_left h)
        exact ⟨y, keep j h y hy⟩
  obtain ⟨x, hx, h1, h2⟩ := main S subset_rfl
  have : ∀ i, ∃ y : Y i, (i ∉ S → y = e i) ∧ ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f y = x := fun i => by
    by_cases h : i ∈ S
    · obtain ⟨y, hy⟩ := h2 i h
      exact ⟨y, fun n => absurd h n, hy⟩
    · exact ⟨e i, fun _ => rfl, h1 i h⟩
  choose e' h3 h4 using this
  exact ⟨x, e', hx, S.eventually_cofinite_notMem.mono h3, h4⟩
end

-- MultilinearMap.lean, lines 10–116
section
open Function
namespace Multi

section
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem eqv_lift {b : O → End ℂ Y} {a : O → End ℂ X} {f : Y →ₗ[ℂ] X} (hf : IsEquivariant₂ b a f) (α : FreeAlgebra ℂ O) :
    ∀ v, f (FreeAlgebra.lift ℂ b α v) = FreeAlgebra.lift ℂ a α (f v) := by
  induction α with
  | grade0 r => intro v; rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 o => intro v; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact hf o v
  | mul p q hp hq => intro v; rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp, hq]
  | add p q hp hq => intro v; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]

theorem commute_lift {a : O → End ℂ X} {c : End ℂ X} (h : ∀ o, Commute c (a o)) (α : FreeAlgebra ℂ O) :
    Commute c (FreeAlgebra.lift ℂ a α) :=
  LinearMap.ext (eqv_lift (b := a) (a := a) (f := c) (fun o y => LinearMap.congr_fun (h o).eq y) α)

theorem generates {b : O → End ℂ Y} (hb : Simple b) {e : Y} (he : e ≠ 0) (y : Y) :
    ∃ α : FreeAlgebra ℂ O, FreeAlgebra.lift ℂ b α e = y := by
  let L : FreeAlgebra ℂ O →ₗ[ℂ] Y := LinearMap.applyₗ e ∘ₗ (FreeAlgebra.lift ℂ b).toLinearMap
  have hL : ∀ α, L α = FreeAlgebra.lift ℂ b α e := fun _ => rfl
  rcases hb.2 (LinearMap.range L) (by
    rintro o _ ⟨α, rfl⟩
    exact ⟨FreeAlgebra.ι ℂ o * α, by rw [hL, hL, map_mul, Module.End.mul_apply, FreeAlgebra.lift_ι_apply]⟩) with h | h
  · have h1 : e ∈ LinearMap.range L := ⟨1, by rw [hL, map_one]; rfl⟩
    rw [h] at h1
    exact absurd ((Submodule.mem_bot ℂ).1 h1) he
  · have h1 : y ∈ LinearMap.range L := by rw [h]; trivial
    exact h1
end

section
variable {ι M : Type} {Y : ι → Type} [Monoid M] (T : ∀ i, Y i → M) (hT : ∀ i j, i ≠ j → ∀ u v, Commute (T i u) (T j v))

def P (S : Finset ι) (y : ∀ i, Y i) : M := S.noncommProd (fun i => T i (y i)) fun i _ j _ h => hT i j h _ _

theorem P_update {S : Finset ι} {i : ι} (hi : i ∉ S) (y : ∀ i, Y i) (v : Y i) : P T hT S (update y i v) = P T hT S y :=
  Finset.noncommProd_congr rfl (fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]) _

theorem P_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (y : ∀ i, Y i) : P T hT (insert i S) y = P T hT S y * T i (y i) :=
  Finset.noncommProd_insert_of_notMem' _ _ _ _ hi
end
end Multi
open Multi

theorem build : Build := by
  intro ι X O Y _ _ _ _ a b e ha hb x hx hf
  choose f₀ hf₀ hfe using hf
  have he : ∀ i, e i ≠ 0 := fun i h => hx (by rw [← hfe i, h, map_zero])
  choose α hα using fun i (y : Y i) => generates (hb i).1 (he i) y
  let T : ∀ i, Y i → End ℂ X := fun i y => FreeAlgebra.lift ℂ (a i) (α i y)
  have haT : ∀ i j, i ≠ j → ∀ o v, Commute (a i o) (T j v) := fun i j h o v => commute_lift (ha.1 i j h o) _
  have hT : ∀ i j, i ≠ j → ∀ u v, Commute (T i u) (T j v) := fun i j h u v =>
    commute_lift (fun o => (haT j i h.symm o u).symm) _
  have hTx : ∀ i v, T i v x = f₀ i v := fun i v => by
    have h := eqv_lift (hf₀ i) (α i v) (e i)
    rw [hα, hfe] at h
    exact h.symm
  let m : (∀ i, Y i) → X := fun y => if h : {j | y j ≠ e j}.Finite then P T hT h.toFinset y x else 0
  have hpos : ∀ y (h : {j | y j ≠ e j}.Finite), m y = P T hT h.toFinset y x := fun y h => dite_eq_left h
  have hneg : ∀ y, ¬ {j | y j ≠ e j}.Finite → m y = 0 := fun y h => dite_eq_right h
  have main : ∀ y i, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ ∀ v, m (update y i v) = f v := by
    intro y i
    by_cases h : {j | j ≠ i ∧ y j ≠ e j}.Finite
    · have hi : i ∉ h.toFinset := by simp
      have hc : ∀ o, Commute (a i o) (P T hT h.toFinset y) := fun o =>
        Finset.noncommProd_commute _ _ _ _ fun j hj => haT i j (ne_of_mem_of_not_mem hj hi).symm o _
      refine ⟨P T hT h.toFinset y ∘ₗ f₀ i, fun o v => ?_, fun v => ?_⟩
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, hf₀ i o v]
        exact (LinearMap.congr_fun (hc o).eq _).symm
      · have hv : {j | update y i v j ≠ e j}.Finite := (h.insert i).subset fun j hj => by
          by_cases hji : j = i
          · exact Or.inl hji
          · refine Or.inr ⟨hji, ?_⟩
            have hj' : update y i v j ≠ e j := hj
            rwa [update_of_ne hji] at hj'
        rw [hpos _ hv, LinearMap.comp_apply]
        by_cases hve : v = e i
        · have hS : hv.toFinset = h.toFinset := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hve]
            · simp [hji]
          rw [hS, P_update T hT hi, hve, hfe]
        · have hS : hv.toFinset = insert i h.toFinset := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hve]
            · simp [hji]
          rw [hS, P_insert T hT hi, P_update T hT hi, update_self, Module.End.mul_apply, hTx]
    · refine ⟨0, fun o v => by simp, fun v => hneg _ fun hv => h (hv.subset fun j hj => ?_)⟩
      show update y i v j ≠ e j
      rw [update_of_ne hj.1]
      exact hj.2
  refine ⟨MultilinearMap.mk' m (fun y i u v => ?_) (fun y i c v => ?_), ?_, fun y i o => ?_⟩
  · obtain ⟨f, -, h⟩ := main y i
    rw [h, h, h, map_add]
  · obtain ⟨f, -, h⟩ := main y i
    rw [h, h, map_smul]
  · have h : {j | e j ≠ e j}.Finite := by simp
    have hS : h.toFinset = ∅ := by ext j; simp
    show m e = x
    rw [hpos e h, hS]
    rfl
  · obtain ⟨f, hf, h⟩ := main y i
    show m (update y i (b i o (y i))) = a i o (m y)
    rw [h, hf, ← h, update_eq_self]
end

-- Bijectivity.lean, lines 10–159
section
open Function
namespace Multi

theorem rank_one {V : Type} [AddCommGroup V] [Module ℂ V] (N : Submodule ℂ (End ℂ V))
    (hN : ∀ (l : V →ₗ[ℂ] ℂ) v, l.smulRight v ∈ N) (s : Finset V) : ∃ φ ∈ N, ∀ v ∈ s, φ v = v := by
  let B := Module.Free.chooseBasis ℂ V
  refine ⟨∑ j ∈ s.biUnion fun v => (B.repr v).support, (B.coord j).smulRight (B j), N.sum_mem fun j _ => hN _ _, fun v hv => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ (B.linearCombination_repr v)
  rw [Finsupp.linearCombination_apply_of_mem_supported ℂ (s := s.biUnion fun v => (B.repr v).support)
    ((Finsupp.mem_supported ℂ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun v => (B.repr v).support) hv)))]
  rfl

variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]

def atOne (i : ι) : End ℂ (Y i) →ₗ[ℂ] End ℂ (⨂[ℂ] j, Y j) :=
  (mapMultilinear ℂ Y Y).toLinearMap (fun _ => LinearMap.id) i

theorem atOne_tprod (i : ι) (φ : End ℂ (Y i)) (y : ∀ j, Y j) : atOne i φ (tprod ℂ y) = tprod ℂ (update y i (φ (y i))) := by
  show PiTensorProduct.map (update (fun j => (LinearMap.id : Y j →ₗ[ℂ] Y j)) i φ) (tprod ℂ y) = _
  rw [map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem atOne_mul (i : ι) (φ ψ : End ℂ (Y i)) (t : ⨂[ℂ] j, Y j) : atOne i φ (atOne i ψ t) = atOne i (φ * ψ) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y => simp only [map_smul, atOne_tprod, update_self, update_idem, Module.End.mul_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem atOne_one (i : ι) (t : ⨂[ℂ] j, Y j) : atOne i 1 t = t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y => rw [map_smul, atOne_tprod, Module.End.one_apply, update_eq_self]
  | add x y hx hy => rw [map_add, hx, hy]

theorem atOne_finite (i : ι) (t : ⨂[ℂ] j, Y j) :
    ∃ s : Finset (Y i), ∀ φ ψ : End ℂ (Y i), (∀ v ∈ s, φ v = ψ v) → atOne i φ t = atOne i ψ t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    exact ⟨{y i}, fun φ ψ h => by rw [map_smul, map_smul, atOne_tprod, atOne_tprod, h _ (Finset.mem_singleton_self _)]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    exact ⟨s ∪ s', fun φ ψ h => by
      rw [map_add, map_add, hs φ ψ fun v hv => h v (Finset.mem_union_left _ hv),
        hs' φ ψ fun v hv => h v (Finset.mem_union_right _ hv)]⟩

theorem zero_of_rank_one (i : ι) {e : Y i} (he : e ≠ 0) (t : ⨂[ℂ] j, Y j)
    (h : ∀ l : Y i →ₗ[ℂ] ℂ, atOne i (l.smulRight e) t = 0) : t = 0 := by
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one ℂ he
  obtain ⟨s, hs⟩ := atOne_finite i t
  obtain ⟨φ, hφ, h1⟩ := rank_one (LinearMap.ker (LinearMap.applyₗ t ∘ₗ atOne (Y := Y) i)) (fun l v => by
    show atOne i (l.smulRight v) t = 0
    have hl : l.smulRight v = μ.smulRight v * l.smulRight e := by
      ext u
      rw [Module.End.mul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, hμ,
        smul_eq_mul, mul_one]
    rw [hl, ← atOne_mul, h, map_zero]) s
  rw [← atOne_one i t, ← hs φ 1 h1]
  exact hφ

def off (e : ∀ j, Y j) (S : Finset ι) : Submodule ℂ (⨂[ℂ] j, Y j) :=
  Submodule.span ℂ {t | ∃ y : ∀ j, Y j, (∀ j, j ∉ S → y j = e j) ∧ t = PiTensorProduct.tprod ℂ y}

theorem off_mono (e : ∀ j, Y j) {S S' : Finset ι} (h : S ⊆ S') : off e S ≤ off e S' :=
  Submodule.span_mono fun _ ⟨y, hy, ht⟩ => ⟨y, fun j hj => hy j fun hj' => hj (h hj'), ht⟩

theorem exists_off (e : ∀ j, Y j) {t : ⨂[ℂ] j, Y j} (ht : t ∈ restricted e) : ∃ S, t ∈ off e S := by
  refine Submodule.span_induction (p := fun t _ => ∃ S, t ∈ off e S) ?_ ⟨∅, zero_mem _⟩ ?_ ?_ ht
  · rintro _ ⟨y, hy, rfl⟩
    have h := eventually_cofinite.1 hy
    exact ⟨h.toFinset, Submodule.subset_span ⟨y, fun j hj => by_contra fun hne => hj (h.mem_toFinset.2 hne), rfl⟩⟩
  · rintro x y - - ⟨S, hS⟩ ⟨S', hS'⟩
    exact ⟨S ∪ S', add_mem (off_mono e Finset.subset_union_left hS) (off_mono e Finset.subset_union_right hS')⟩
  · rintro c x - ⟨S, hS⟩
    exact ⟨S, Submodule.smul_mem _ _ hS⟩

theorem off_step (e : ∀ j, Y j) (S : Finset ι) (i : ι) (l : Y i →ₗ[ℂ] ℂ) :
    off e (insert i S) ≤ (off e S).comap (atOne i (l.smulRight (e i))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  show atOne i (l.smulRight (e i)) (tprod ℂ y) ∈ off e S
  rw [atOne_tprod, LinearMap.smulRight_apply, MultilinearMap.map_update_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun j hj => ?_, rfl⟩)
  by_cases h : j = i
  · subst h; exact update_self ..
  · rw [update_of_ne h]
    exact hy j fun hj' => (Finset.mem_insert.1 hj').elim h hj

theorem stable_zero (e : ∀ j, Y j) (K : Submodule ℂ (⨂[ℂ] j, Y j)) (hK : ∀ i φ, ∀ t ∈ K, atOne i φ t ∈ K)
    (he : tprod ℂ e ∉ K) (S : Finset ι) : ∀ t ∈ off e S, t ∈ K → t = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro t ht htK
    have hle : off e ∅ ≤ Submodule.span ℂ {PiTensorProduct.tprod ℂ e} := Submodule.span_mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_singleton_iff.2 (congrArg _ (funext fun j => hy j (Finset.notMem_empty j))))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle ht)
    by_cases hc : c = 0
    · rw [hc, zero_smul]
    · exact absurd ((K.smul_mem_iff hc).1 htK) he
  | insert i S _ ih =>
    intro t ht htK
    have hei : e i ≠ 0 := fun h => he (by rw [MultilinearMap.map_coord_zero _ i h]; exact zero_mem _)
    exact zero_of_rank_one i hei t fun l => ih _ (off_step e S i l ht) (hK i _ t htK)

theorem restricted_stable (e : ∀ j, Y j) (i : ι) (φ : End ℂ (Y i)) : restricted e ≤ (restricted e).comap (atOne i φ) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  show atOne i φ (tprod ℂ y) ∈ restricted e
  rw [atOne_tprod]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  filter_upwards [hy, eventually_cofinite_ne i] with j h1 h2
  rw [update_of_ne h2, h1]
end Multi
open Multi

theorem asBijective : AsBijective := by
  intro hD ι X O Y _ _ _ _ a b e ha hb m hm hmb
  have hE : ∀ y i, IsEquivariant₂ (b i) (a i) (m.toLinearMap y i) := fun y i o v => by
    have h := hmb (update y i v) i o
    rw [update_self, update_idem] at h
    exact h
  have hA : ∀ i (α : FreeAlgebra ℂ (O i)) t,
      lift m (atOne i (FreeAlgebra.lift ℂ (b i) α) t) = FreeAlgebra.lift ℂ (a i) α (lift m t) := by
    intro i α t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r y =>
      have h := eqv_lift (hE y i) α (y i)
      rw [MultilinearMap.toLinearMap_apply, MultilinearMap.toLinearMap_apply, update_eq_self] at h
      simp only [map_smul, atOne_tprod, lift.tprod, h]
    | add x y hx hy => rw [(atOne i _).map_add, (lift m).map_add, (lift m).map_add, hx, hy, LinearMap.map_add]
  constructor
  · refine (ha.2.2 _ ?_).resolve_left fun h => hm ?_
    · rintro ⟨i, o⟩ _ ⟨t, ht, rfl⟩
      refine ⟨_, restricted_stable e i (FreeAlgebra.lift ℂ (b i) (FreeAlgebra.ι ℂ o)) ht, ?_⟩
      rw [hA, FreeAlgebra.lift_ι_apply]
    · have h1 : m e ∈ (restricted e).map (lift m) :=
        ⟨tprod ℂ e, Submodule.subset_span ⟨e, Eventually.of_forall fun _ => rfl, rfl⟩, lift.tprod e⟩
      rw [h] at h1
      exact (Submodule.mem_bot ℂ).1 h1
  · intro t ht h0
    obtain ⟨S, hS⟩ := exists_off e ht
    refine stable_zero e (LinearMap.ker (lift m)) (fun i φ u hu => ?_) (fun h => hm ?_) S t hS h0
    · obtain ⟨s, hs⟩ := atOne_finite i u
      obtain ⟨α, hα⟩ := hD (O i) (Y i) (b i) (hb i).1 (hb i).2 s φ
      rw [LinearMap.mem_ker, ← hs _ φ hα, hA, LinearMap.mem_ker.1 hu, map_zero]
    · rw [← lift.tprod (φ := m) e]
      exact h
end

-- Factorisation.lean, lines 100–104
section
theorem restricted_congr {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] {e e' : ∀ i, Y i}
    (h : ∀ᶠ i in cofinite, e' i = e i) : restricted e' = restricted e := by
  refine congrArg (Submodule.span ℂ) (Set.ext fun t => exists_congr fun y => and_congr_left' ⟨fun q => ?_, fun q => ?_⟩)
  · exact (q.and h).mono fun i r => r.1.trans r.2
  · exact (q.and h).mono fun i r => r.1.trans r.2.symm
end

end JSP1038.Flath
