import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.Analysis.Complex.Basic

-- Extracted from constantterm/gln 9924a353, Apache 2.0, GLN-LICENSE.
-- DualComplex.lean lines 225–460, with reduced imports and dif_pos renamed to dite_eq_left. See SOURCES.md.
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace JSP1038LocalDeRham
namespace KernelRepresentationShift
variable {T Γ : Type} [CommRing T] [Group Γ]

def kerSub {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : Subrepresentation X.ρ where
  toSubmodule := LinearMap.ker f.hom.toLinearMap
  apply_mem_toSubmodule g v hv := by
    have h : f.hom v = 0 := hv
    show f.hom (X.ρ g v) = 0
    rw [Rep.hom_comm_apply, h, map_zero]

def kerRep {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : Rep.{0} T Γ := Rep.of (kerSub f).toRepresentation

def kerIncl {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : kerRep f ⟶ X :=
  Rep.ofHom ⟨(kerSub f).toSubmodule.subtype, fun g => by ext v; rfl⟩

def kerLift {W X Y : Rep.{0} T Γ} (f : X ⟶ Y) (g : W ⟶ X) (h : ∀ w, f.hom (g.hom w) = 0) : W ⟶ kerRep f :=
  Rep.ofHom ⟨LinearMap.codRestrict (kerSub f).toSubmodule g.hom.toLinearMap h, fun a => by
    ext v
    exact Rep.hom_comm_apply g a v⟩

theorem kerIncl_apply {X Y : Rep.{0} T Γ} (f : X ⟶ Y) (z : kerRep f) : (kerIncl f).hom z = z.1 := rfl
theorem kerIncl_zero {X Y : Rep.{0} T Γ} (f : X ⟶ Y) (z : kerRep f) : f.hom ((kerIncl f).hom z) = 0 := z.2
theorem kerLift_apply {W X Y : Rep.{0} T Γ} (f : X ⟶ Y) (g : W ⟶ X) (h : ∀ w, f.hom (g.hom w) = 0) (w : W) :
    (kerIncl f).hom ((kerLift f g h).hom w) = g.hom w := rfl
theorem kerIncl_inj {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : Function.Injective (kerIncl f).hom :=
  Subtype.val_injective
theorem kerIncl_range {X Y : Rep.{0} T Γ} (f : X ⟶ Y) (v : X) (h : f.hom v = 0) : v ∈ Set.range (kerIncl f).hom :=
  ⟨⟨v, h⟩, rfl⟩

theorem shortExact_of (S : ShortComplex (Rep.{0} T Γ)) (inj : Function.Injective S.f.hom)
    (surj : Function.Surjective S.g.hom) (ex : ∀ v, S.g.hom v = 0 → v ∈ Set.range S.f.hom) : S.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful S (forget₂ (Rep.{0} T Γ) (ModuleCat T)),
      ShortComplex.moduleCat_exact_iff]
    intro v hv
    exact ex v hv
  mono_f := (Rep.mono_iff_injective _).2 inj
  epi_g := (Rep.epi_iff_surjective _).2 surj

structure AcyclicResolution₂ (T Γ : Type) [CommRing T] [Group Γ] : Type 1 where
  M : Rep.{0} T Γ
  X : ℕ → Rep.{0} T Γ
  d : ∀ k, X k ⟶ X (k + 1)
  e : M ⟶ X 0
  sq : ∀ k v, (d (k + 1)).hom ((d k).hom v) = 0
  inj : Function.Injective e.hom
  ex0 : ∀ v, (d 0).hom v = 0 ↔ v ∈ Set.range e.hom
  ex : ∀ k v, (d (k + 1)).hom v = 0 → v ∈ Set.range (d k).hom
  ac : ∀ k j (x : groupCohomology (X k) (j + 1)), x = 0

def AcyclicResolution₂.shift (Q : AcyclicResolution₂ T Γ) : AcyclicResolution₂ T Γ where
  M := kerRep (Q.d 1)
  X k := Q.X (k + 1)
  d k := Q.d (k + 1)
  e := kerIncl (Q.d 1)
  sq k v := Q.sq (k + 1) v
  inj := kerIncl_inj _
  ex0 v := ⟨fun h => kerIncl_range _ v h, fun ⟨z, hz⟩ => hz ▸ kerIncl_zero _ z⟩
  ex k v h := Q.ex (k + 1) v h
  ac k := Q.ac (k + 1)

def AcyclicResolution₂.proj (Q : AcyclicResolution₂ T Γ) : Q.X 0 ⟶ Q.shift.M := kerLift (Q.d 1) (Q.d 0) (Q.sq 0)

theorem AcyclicResolution₂.proj_apply (Q : AcyclicResolution₂ T Γ) (u : Q.X 0) : Q.shift.e.hom (Q.proj.hom u) = (Q.d 0).hom u := rfl

theorem AcyclicResolution₂.proj_e (Q : AcyclicResolution₂ T Γ) : Q.e ≫ Q.proj = 0 := by
  ext m
  apply Q.shift.inj
  show Q.shift.e.hom (Q.proj.hom (Q.e.hom m)) = Q.shift.e.hom 0
  rw [Q.proj_apply, map_zero, (Q.ex0 _).2 ⟨m, rfl⟩]
  rfl

theorem AcyclicResolution₂.proj_ker (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) (h : Q.proj.hom v = 0) : v ∈ Set.range Q.e.hom := by
  apply (Q.ex0 v).1
  rw [← Q.proj_apply, h, map_zero]
  rfl

def AcyclicResolution₂.resolutionShortComplex (Q : AcyclicResolution₂ T Γ) : ShortComplex (Rep.{0} T Γ) := ShortComplex.mk Q.e Q.proj Q.proj_e

theorem AcyclicResolution₂.resolutionShortComplex_shortExact (Q : AcyclicResolution₂ T Γ) : Q.resolutionShortComplex.ShortExact := by
  refine shortExact_of _ Q.inj ?_ ?_
  · intro z
    obtain ⟨u, hu⟩ := Q.ex 0 (Q.shift.e.hom z) (kerIncl_zero _ z)
    exact ⟨u, Q.shift.inj (by show Q.shift.e.hom (Q.proj.hom u) = _; rw [Q.proj_apply, hu])⟩
  · exact fun v hv => Q.proj_ker v hv

def AcyclicResolution₂.IsClosedInvariant₂ (Q : AcyclicResolution₂ T Γ) (k : ℕ) (v : Q.X k) : Prop := (∀ γ, (Q.X k).ρ γ v = v) ∧ (Q.d k).hom v = 0

theorem AcyclicResolution₂.exists_invariant_of_isClosedInvariant_zero (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) (h : Q.IsClosedInvariant₂ 0 v) : ∃ m : Q.M.ρ.invariants, Q.e.hom m.1 = v := by
  obtain ⟨m, hm⟩ := (Q.ex0 v).1 h.2
  refine ⟨⟨m, fun γ => Q.inj ?_⟩, hm⟩
  rw [Rep.hom_comm_apply, hm, h.1]

def AcyclicResolution₂.cl0 (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) : groupCohomology Q.M 0 := by
  classical
  exact if h : ∃ m : Q.M.ρ.invariants, Q.e.hom m.1 = v then (H0Iso Q.M).inv h.choose else 0

theorem AcyclicResolution₂.class_zero_augmentation_eq_H0Iso_inv (Q : AcyclicResolution₂ T Γ) (m : Q.M.ρ.invariants) : Q.cl0 (Q.e.hom m.1) = (H0Iso Q.M).inv m := by
  have h : ∃ m' : Q.M.ρ.invariants, Q.e.hom m'.1 = Q.e.hom m.1 := ⟨m, rfl⟩
  have e : h.choose = m := Subtype.ext (Q.inj h.choose_spec)
  rw [AcyclicResolution₂.cl0, dite_eq_left h, e]

def AcyclicResolution₂.cl : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ), Q.X k → groupCohomology Q.M k
  | 0, Q => Q.cl0
  | k + 1, Q => fun v => δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift v)

theorem map_H0 {A B : Rep.{0} T Γ} (f : A ⟶ B) (m : A.ρ.invariants) (m' : B.ρ.invariants)
    (h : f.hom m.1 = m'.1) : map (.id Γ) f 0 ((H0Iso A).inv m) = (H0Iso B).inv m' := by
  apply (ModuleCat.mono_iff_injective (H0Iso B).hom).1 inferInstance
  rw [map_id_comp_H0Iso_hom_apply]
  simp only [Iso.inv_hom_id_apply]
  exact Subtype.ext h

theorem H0Iso_inv_injective (A : Rep.{0} T Γ) : Function.Injective (H0Iso A).inv :=
  (ModuleCat.mono_iff_injective (H0Iso A).inv).1 inferInstance

theorem AcyclicResolution₂.zero_of (Q : AcyclicResolution₂ T Γ) (j : ℕ) : Limits.IsZero (groupCohomology Q.resolutionShortComplex.X₂ (j + 1)) :=
  haveI : Subsingleton (groupCohomology Q.resolutionShortComplex.X₂ (j + 1)) :=
    ⟨fun a b => (Q.ac 0 j a).trans (Q.ac 0 j b).symm⟩
  ModuleCat.isZero_of_subsingleton _

theorem AcyclicResolution₂.isClosedInvariant_augmentation (Q : AcyclicResolution₂ T Γ) (m : Q.M.ρ.invariants) : Q.IsClosedInvariant₂ 0 (Q.e.hom m.1) :=
  ⟨fun γ => by rw [← Rep.hom_comm_apply, m.2 γ], (Q.ex0 _).2 ⟨_, rfl⟩⟩

def AcyclicResolution₂.invariantsToShiftInvariants (Q : AcyclicResolution₂ T Γ) (u : (Q.X 0).ρ.invariants) : Q.shift.M.ρ.invariants :=
  ⟨Q.proj.hom u.1, fun γ => by rw [← Rep.hom_comm_apply, u.2 γ]⟩

theorem mod_lin {A B : ModuleCat.{0} T} (f : A ⟶ B) (t : T) (a b : A) : f (t • a + b) = t • f a + f b := by
  simp

theorem cl_surj : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ) (x : groupCohomology Q.M k), ∃ v, Q.IsClosedInvariant₂ k v ∧ AcyclicResolution₂.cl k Q v = x
  | 0, Q, x => by
    induction x using H0_induction_on with
    | h m => exact ⟨Q.e.hom m.1, Q.isClosedInvariant_augmentation m, Q.class_zero_augmentation_eq_H0Iso_inv m⟩
  | k + 1, Q, x => by
    have h : Epi (δ Q.resolutionShortComplex_shortExact k (k + 1) rfl) := epi_δ_of_isZero Q.resolutionShortComplex_shortExact k (Q.zero_of k)
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 h x
    obtain ⟨v, hv, e⟩ := cl_surj k Q.shift y
    exact ⟨v, hv, by rw [← hy, ← e]; rfl⟩

theorem cl_lin : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ) (v v' : Q.X k) (t : T), Q.IsClosedInvariant₂ k v → Q.IsClosedInvariant₂ k v' →
    AcyclicResolution₂.cl k Q (t • v + v') = t • AcyclicResolution₂.cl k Q v + AcyclicResolution₂.cl k Q v'
  | 0, Q, v, v', t, hv, hv' => by
    obtain ⟨m, rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v hv
    obtain ⟨m', rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v' hv'
    have e : t • Q.e.hom m.1 + Q.e.hom m'.1 = Q.e.hom (t • m + m').1 := by simp
    show Q.cl0 _ = t • Q.cl0 _ + Q.cl0 _
    rw [e, Q.class_zero_augmentation_eq_H0Iso_inv, Q.class_zero_augmentation_eq_H0Iso_inv, Q.class_zero_augmentation_eq_H0Iso_inv, map_add, map_smul]
  | k + 1, Q, v, v', t, hv, hv' => by
    show δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift (t • v + v')) =
      t • δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift v) + δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift v')
    refine (congrArg (fun x => δ Q.resolutionShortComplex_shortExact k (k + 1) rfl x) (cl_lin k Q.shift v v' t hv hv')).trans ?_
    exact mod_lin _ t _ _

theorem cl_zero (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) (h : Q.IsClosedInvariant₂ 0 v) (h0 : AcyclicResolution₂.cl 0 Q v = 0) : v = 0 := by
  obtain ⟨m, rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v h
  have e : (H0Iso Q.M).inv m = (H0Iso Q.M).inv 0 := by
    rw [← Q.class_zero_augmentation_eq_H0Iso_inv, map_zero]; exact h0
  rw [H0Iso_inv_injective _ e]; simp

theorem cl_ker : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ) (v : Q.X (k + 1)), Q.IsClosedInvariant₂ (k + 1) v →
    (AcyclicResolution₂.cl (k + 1) Q v = 0 ↔ ∃ u, (∀ γ, (Q.X k).ρ γ u = u) ∧ (Q.d k).hom u = v)
  | 0, Q, v, hv => by
    obtain ⟨z, rfl⟩ := Q.shift.exists_invariant_of_isClosedInvariant_zero v hv
    have hc : AcyclicResolution₂.cl 1 Q (Q.shift.e.hom z.1) = δ Q.resolutionShortComplex_shortExact 0 1 rfl ((H0Iso Q.shift.M).inv z) := by
      show δ Q.resolutionShortComplex_shortExact 0 1 rfl (Q.shift.cl0 _) = _
      rw [Q.shift.class_zero_augmentation_eq_H0Iso_inv]
    have hX := mapShortComplex₃_exact Q.resolutionShortComplex_shortExact (i := 0) rfl
    rw [hc]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 hX _ h
      induction w using H0_induction_on with
      | h u =>
        have hw' : map (.id Γ) Q.proj 0 ((H0Iso (Q.X 0)).inv u) = (H0Iso Q.shift.M).inv z := hw
        rw [map_H0 Q.proj u (Q.invariantsToShiftInvariants u) rfl] at hw'
        have e := H0Iso_inv_injective _ hw'
        refine ⟨u.1, u.2, ?_⟩
        exact (Q.proj_apply u.1).symm.trans (congrArg (fun y => Q.shift.e.hom y.1) e)
    · rintro ⟨u, hu, e⟩
      have e2 : Q.invariantsToShiftInvariants ⟨u, hu⟩ = z := Subtype.ext (Q.shift.inj (by rw [← e]; exact Q.proj_apply u))
      rw [← e2, ← map_H0 Q.proj ⟨u, hu⟩ (Q.invariantsToShiftInvariants ⟨u, hu⟩) rfl]
      exact ConcreteCategory.congr_hom (mapShortComplex₃ Q.resolutionShortComplex_shortExact (i := 0) rfl).zero _
  | k + 1, Q, v, hv => by
    have h : Mono (δ Q.resolutionShortComplex_shortExact (k + 1) (k + 2) rfl) := mono_δ_of_isZero Q.resolutionShortComplex_shortExact (k + 1) (Q.zero_of k)
    have hi := (ModuleCat.mono_iff_injective _).1 h
    refine Iff.trans ?_ (cl_ker k Q.shift v hv)
    exact map_eq_zero_iff _ hi

structure AcyclicResolution₂.Mor (Q Q' : AcyclicResolution₂ T Γ) where
  fM : Q.M ⟶ Q'.M
  f : ∀ k, Q.X k ⟶ Q'.X k
  comm : ∀ k v, (f (k + 1)).hom ((Q.d k).hom v) = (Q'.d k).hom ((f k).hom v)
  comm_e : ∀ m, (f 0).hom (Q.e.hom m) = Q'.e.hom (fM.hom m)

variable {Q Q' : AcyclicResolution₂ T Γ}

def AcyclicResolution₂.Mor.shift (F : AcyclicResolution₂.Mor Q Q') : AcyclicResolution₂.Mor Q.shift Q'.shift where
  fM := kerLift (Q'.d 1) (kerIncl (Q.d 1) ≫ F.f 1) (fun (w : kerRep (Q.d 1)) => by
    show (Q'.d 1).hom ((F.f 1).hom ((kerIncl (Q.d 1)).hom w)) = 0
    rw [← F.comm, kerIncl_zero, map_zero])
  f k := F.f (k + 1)
  comm k v := F.comm (k + 1) v
  comm_e m := rfl

def AcyclicResolution₂.Mor.shortExactMap (F : AcyclicResolution₂.Mor Q Q') : Q.resolutionShortComplex ⟶ Q'.resolutionShortComplex where
  τ₁ := F.fM
  τ₂ := F.f 0
  τ₃ := F.shift.fM
  comm₁₂ := by
    ext m
    exact (F.comm_e m).symm
  comm₂₃ := by
    ext u
    apply Q'.shift.inj
    exact ((Q'.proj_apply _).trans (F.comm 0 u).symm)

theorem cl_nat : ∀ (k : ℕ) (Q Q' : AcyclicResolution₂ T Γ) (F : AcyclicResolution₂.Mor Q Q') (v : Q.X k), Q.IsClosedInvariant₂ k v →
    AcyclicResolution₂.cl k Q' ((F.f k).hom v) = map (.id Γ) F.fM k (AcyclicResolution₂.cl k Q v)
  | 0, Q, Q', F, v, hv => by
    obtain ⟨m, rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v hv
    let m' : Q'.M.ρ.invariants := ⟨F.fM.hom m.1, fun γ => by rw [← Rep.hom_comm_apply, m.2 γ]⟩
    show Q'.cl0 _ = map (.id Γ) F.fM 0 (Q.cl0 _)
    rw [F.comm_e, Q.class_zero_augmentation_eq_H0Iso_inv, map_H0 F.fM m m' rfl, ← Q'.class_zero_augmentation_eq_H0Iso_inv]
  | k + 1, Q, Q', F, v, hv => by
    have e := cl_nat k Q.shift Q'.shift F.shift v hv
    have n := ConcreteCategory.congr_hom
      (δ_naturality Q.resolutionShortComplex_shortExact Q'.resolutionShortComplex_shortExact F.shortExactMap k (k + 1) rfl) (AcyclicResolution₂.cl k Q.shift v)
    exact (congrArg (fun x => δ Q'.resolutionShortComplex_shortExact k (k + 1) rfl x) e).trans n.symm

end KernelRepresentationShift
end JSP1038LocalDeRham
