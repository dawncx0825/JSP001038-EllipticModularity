import JSP1038.Tower
noncomputable section
namespace JSP1038
set_option maxHeartbeats 1300000
open Module
variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem from_annihilator [IsSimpleModule R M] (x : M) (hx : x ≠ 0) (y : N) (hy : y ≠ 0)
    (h : ∀ a : R, a • x = 0 → a • y = 0) :
    ∃ j : M →ₗ[R] N, Function.Injective j ∧ j x = y := by
  let f := LinearMap.toSpanSingleton R M x
  let k := LinearMap.toSpanSingleton R N y
  have h1 : f 1 = x := one_smul R x
  have sur := f.surjective_or_eq_zero.resolve_right fun e => hx (by rw [← h1, e]; rfl)
  have le : LinearMap.ker f ≤ LinearMap.ker k := fun a ha => h a ha
  let e := f.quotKerEquivOfSurjective sur
  let j := ((LinearMap.ker f).liftQ k le).comp e.symm.toLinearMap
  have jx : j x = y := by
    have hx' : e (Submodule.Quotient.mk 1) = x := h1
    change (LinearMap.ker f).liftQ k le (e.symm x) = y
    rw [← hx', LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
    exact one_smul R y
  exact ⟨j,j.injective_or_eq_zero.resolve_right (fun hz => hy (by rw [← jx, hz]; rfl)),jx⟩

/-- A system of homogeneous constraints on W is cut out by at most dim W members. -/
theorem finite_constraints {ι W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (P : ι → Submodule ℂ W) :
    ∃ s : Finset ι, s.card ≤ finrank ℂ W ∧ ∀ w : W, (∀ i ∈ s, w ∈ P i) → ∀ i, w ∈ P i := by
  classical
  let D (s : Finset ι) : Submodule ℂ W := ⨅ i ∈ s, P i
  have mem (s : Finset ι) (w : W) : w ∈ D s ↔ ∀ i ∈ s, w ∈ P i := by
    simp only [D, Submodule.mem_iInf]
  let B (s : Finset ι) := s.card + finrank ℂ (D s) ≤ finrank ℂ W
  have hex : ∃ d : ℕ, ∃ s, B s ∧ finrank ℂ (D s) = d :=
    ⟨_, ∅, by simpa [B] using (D ∅).finrank_le, rfl⟩
  obtain ⟨s,hs,hmin⟩ := Nat.find_spec hex
  refine ⟨s, (Nat.le_add_right _ _).trans hs, ?_⟩
  intro w hw i
  have le : D (insert i s) ≤ D s := by
    intro z hz
    exact (mem s z).2 fun j hj => (mem _ _).1 hz _ (Finset.mem_insert_of_mem hj)
  have eq : D (insert i s) = D s := by
    apply Submodule.eq_of_le_of_finrank_le le
    by_contra! h
    have hcard := Finset.card_insert_le i s
    have hb : B (insert i s) := by unfold B at *; omega
    have ht := Nat.find_min' hex (show ∃ t, B t ∧ finrank ℂ (D t) = finrank ℂ (D (insert i s))
      from ⟨_,hb,rfl⟩)
    omega
  have hw' : w ∈ D (insert i s) := eq.symm ▸ (mem s w).2 hw
  exact (mem _ _).1 hw' _ (Finset.mem_insert_self _ _)

variable {K : Type} [Field K] [NumberField K] {V W : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Relations may be tested on different classes, provided the same finite-dimensional
space of candidate classes works for every test. The number of tests is not bounded. -/
theorem occurs_of_tests (π : Representation ℂ (Gf K) V) [π.IsIrreducible]
    (x : π.asModule) (hx : x ≠ 0)
    (A : W →+ Tower K)
    (scalar : ∀ (c : ℂ) w, A (c • w) = algebraMap ℂ (RingG K) c • A w)
    (test : ∀ s : Finset {a : RingG K // a • x = 0}, s.card ≤ finrank ℂ W →
      ∃ w, A w ≠ 0 ∧ ∀ a ∈ s, a.val • A w = 0) : Occurs π := by
  let P (a : {a : RingG K // a • x = 0}) : Submodule ℂ W :=
    { carrier := {w | a.val • A w = 0}
      zero_mem' := by change a.val • A 0 = 0; rw [map_zero, smul_zero]
      add_mem' := by
        intro u v (hu : a.val • A u = 0) (hv : a.val • A v = 0)
        change a.val • A (u+v) = 0
        rw [map_add, smul_add, hu, hv, add_zero]
      smul_mem' := by
        intro c u (hu : a.val • A u = 0)
        change a.val • A (c • u) = 0
        rw [scalar, ← mul_smul, ← Algebra.commutes, mul_smul, hu, smul_zero] }
  obtain ⟨s,hs,all⟩ := finite_constraints P
  obtain ⟨w,hw,good⟩ := test s hs
  obtain ⟨j,hj,-⟩ := from_annihilator (R := RingG K) (N := Tower K) x hx (A w) hw
    (fun a ha => all w good ⟨a,ha⟩)
  exact ⟨j,hj⟩
end JSP1038
