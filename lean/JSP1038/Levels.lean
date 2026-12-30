import JSP1038.Relations
import JSP1038.Transport
noncomputable section
namespace JSP1038
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [NumberField K]

def Fits (U V : Level K) (g : Gf K) := ∀ u ∈ V.val, g⁻¹ * u * g ∈ U.val

theorem common_level (U : Level K) (s : Finset (Gf K)) :
    ∃ V : Level K, V.val ≤ U.val ∧ ∀ g ∈ s, Fits U V g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,by simp⟩
  | insert g s _ ih =>
    obtain ⟨V,hv,hs⟩ := ih
    let H := U.val.comap (MulAut.conj g⁻¹).toMonoidHom
    have ho : IsOpen (H : Set (Gf K)) := by
      have hc : Continuous (fun u : Gf K => g⁻¹ * u * (g⁻¹)⁻¹) := by fun_prop
      exact U.property.1.preimage hc
    let L : Level K := ⟨V.val ⊓ H, V.property.1.inter ho,
      V.property.2.inter_right (H.isClosed_of_isOpen ho)⟩
    refine ⟨L,le_trans inf_le_left hv,?_⟩
    intro a ha u hu
    rcases Finset.mem_insert.mp ha with rfl|h
    · have z := hu.2
      change a⁻¹ * u * (a⁻¹)⁻¹ ∈ U.val at z
      rwa [inv_inv] at z
    · exact hs a h u hu.1

variable {M : Type} [AddCommGroup M] [Module (RingG K) M]
/-- Finite support gives a common level for each relation. -/
theorem support_test (x : M) (a : RingG K) :
    ∃ s : Finset (Gf K), ∀ j : M →+ Tower K,
      (∀ g ∈ s, ∀ c : ℂ, j (MonoidAlgebra.single g c • x) =
        MonoidAlgebra.single g c • j x) → j (a • x) = a • j x := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨∅,by intros; simp⟩
  | add a b ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨s ∪ t,fun j hj => ?_⟩
    rw [add_smul, map_add, hs j (fun g h => hj g (Finset.mem_union_left _ h)),
      ht j (fun g h => hj g (Finset.mem_union_right _ h)), add_smul]
  | single g c => exact ⟨{g},fun j hj => hj g (Finset.mem_singleton_self _) c⟩

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- No transition condition on the family of maps j. Only their restrictions to the
specified translates matter. A can have a kernel. -/
theorem occurs_of_levels (π : Representation ℂ (Gf K) V) [π.IsIrreducible]
    (x : π.asModule) (hx : x ≠ 0) (U : Level K)
    (A : W →+ Tower K)
    (scalar : ∀ (c : ℂ) w, A (c • w) = algebraMap ℂ (RingG K) c • A w)
    (levels : ∀ L : Level K, L.val ≤ U.val → ∃ j : π.asModule →+ Tower K,
      j x ≠ 0 ∧ j x ∈ Set.range A ∧ ∀ g, Fits U L g → ∀ c : ℂ,
        j (MonoidAlgebra.single g c • x) = MonoidAlgebra.single g c • j x) :
    Occurs π := by
  classical
  apply occurs_of_tests π x hx A scalar
  intro s _
  choose t ht using fun a : {a : RingG K // a • x = 0} => support_test x a.val
  obtain ⟨L,hle,hfit⟩ := common_level U (s.biUnion t)
  obtain ⟨j,hj,⟨w,hw⟩,move⟩ := levels L hle
  refine ⟨w,hw.symm ▸ hj,fun a ha => ?_⟩
  rw [hw, ← ht a j (fun g hg => move g (hfit g (Finset.mem_biUnion.mpr ⟨a,ha,hg⟩))),
    a.property, map_zero]
end JSP1038
