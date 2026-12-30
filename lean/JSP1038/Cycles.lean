import JSP1038.Realization

/-! Rational ordinary singular homology on the actual double quotient.
Evaluation of cochains on cycles gives the universal coefficient isomorphism
over a field. No finiteness assumption on the set of singular simplices. -/
noncomputable section
namespace JSP1038.Period
open CategoryTheory
variable {K : Type} [Field K] [NumberField K] {U L : Level K} {n : ℕ}
set_option maxHeartbeats 1100000
abbrev Ch (U : Level K) (n : ℕ) := Sing U n →₀ ℚ
abbrev dual (V : Type) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] ℚ

def ev (U : Level K) (n : ℕ) : Cochain U n ≃ₗ[ℚ] dual (Ch U n) :=
  Finsupp.llift ℚ ℚ ℚ _

def face (U : Level K) (n : ℕ) : Ch U (n+1) →ₗ[ℚ] Ch U n :=
  Finsupp.llift _ ℚ ℚ _ fun s => ∑ i : Fin (n+2),
    ((-1 : ℚ)^i.val) • Finsupp.single (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ s) 1

theorem on_one {T W : Type} [AddCommGroup W] [Module ℚ W] (f : T → W) (t : T) :
    Finsupp.llift W ℚ ℚ T f (Finsupp.single t 1) = f t :=
  congrFun ((Finsupp.llift W ℚ ℚ T).symm_apply_apply f) t

theorem mate (c : Cochain U n) :
    ev U (n+1) (deltaQ U n c) = (ev U n c).comp (face U n) := by
  apply (ev U (n+1)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext s
  change coboundary c s = ev U n c (face U n (Finsupp.single s 1))
  simp only [coboundary,face,on_one,map_sum,map_smul,ev,smul_eq_mul]

theorem squares (z : Ch U (n+2)) : face U n (face U (n+1) z) = 0 := by
  classical
  ext t
  have e := DFunLike.congr_fun (mate (deltaQ U n ((ev U n).symm (Finsupp.lapply t)))) z
  rw [deltaQ_sq,map_zero,mate,LinearEquiv.apply_symm_apply] at e
  exact e.symm

def Z (U : Level K) : (n : ℕ) → Submodule ℚ (Ch U n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (face U n)

def toZ (U : Level K) (n : ℕ) : Ch U (n+1) →ₗ[ℚ] Z U n :=
  (face U n).codRestrict _ (by
    cases n with
    | zero => exact fun _ => Submodule.mem_top
    | succ n => exact fun z => squares z)

abbrev bd (U : Level K) (n : ℕ) := LinearMap.range (toZ U n)
abbrev H (U : Level K) (n : ℕ) := (Z U n) ⧸ bd U n

def functional (c : cocycles U n) : dual (H U n) :=
  (bd U n).liftQ ((ev U n c.val).comp (Z U n).subtype) (by
    rintro _ ⟨z,rfl⟩
    change ev U n c.val (face U n z) = 0
    have h := DFunLike.congr_fun (mate c.val) z
    rw [show deltaQ U n c.val = 0 from c.property, map_zero] at h
    exact h.symm)

theorem functional_mk (c : cocycles U n) (z : Z U n) :
    functional c ((bd U n).mkQ z) = ev U n c.val z.val := rfl

def pairing (U : Level K) (n : ℕ) : cocycles U n →ₗ[ℚ] dual (H U n) where
  toFun := functional
  map_add' c d := by
    apply LinearMap.ext; intro t
    obtain ⟨z,rfl⟩ := (bd U n).mkQ_surjective t
    change ev U n (c.val + d.val) z.val = ev U n c.val z.val + ev U n d.val z.val
    rw [map_add,LinearMap.add_apply]
  map_smul' a c := by
    apply LinearMap.ext; intro t
    obtain ⟨z,rfl⟩ := (bd U n).mkQ_surjective t
    change ev U n (a • c.val) z.val = a • ev U n c.val z.val
    rw [map_smul,LinearMap.smul_apply]

theorem factor {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (g : dual V) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ k : dual W, k.comp f = g := by
  let r := ((LinearMap.ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨k,hk⟩ := r.exists_extend
  refine ⟨k,?_⟩
  ext v
  have e := DFunLike.congr_fun hk (f.rangeRestrict v)
  change k (f v) = (LinearMap.ker f).liftQ g h
    (f.quotKerEquivRange.symm ⟨f v,_⟩) at e
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at e
  exact e

theorem ker_pairing (U : Level K) (n : ℕ) : LinearMap.ker (pairing U n) = boundaries U n := by
  ext c
  constructor
  · intro hc
    have h : Z U n ≤ LinearMap.ker (ev U n c.val) := by
      intro z hz
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hc) ((bd U n).mkQ ⟨z,hz⟩)
    cases n with
    | zero =>
      have hz : ev U 0 c.val = 0 := LinearMap.ext fun z => h (Submodule.mem_top)
      exact (show c = 0 from Subtype.ext ((ev U 0).injective
        (hz.trans (map_zero _).symm)))
    | succ n =>
      obtain ⟨k,hk⟩ := factor (face U n) (ev U _ c.val) h
      refine ⟨(ev U n).symm k, Subtype.ext ((ev U _).injective ?_)⟩
      change ev U _ (deltaQ U n ((ev U n).symm k)) = _
      rw [mate, LinearEquiv.apply_symm_apply,hk]
  · cases n with
    | zero => intro h; change c = 0 at h; subst c; exact (LinearMap.ker _).zero_mem
    | succ n =>
      rintro ⟨b,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext; intro t
      obtain ⟨z,rfl⟩ := (bd U _).mkQ_surjective t
      change ev U _ (deltaQ U n b) z.val = 0
      rw [mate,LinearMap.comp_apply,show face U n z.val = 0 from z.property,map_zero]

theorem onto (U : Level K) (n : ℕ) : Function.Surjective (pairing U n) := by
  intro l
  obtain ⟨k,hk⟩ := (l.comp (bd U n).mkQ).exists_extend
  let c := (ev U n).symm k
  have hc : deltaQ U n c = 0 := by
    apply (ev U (n+1)).injective
    rw [mate,map_zero,show ev U n c = k from (ev U n).apply_symm_apply _]
    apply LinearMap.ext; intro z
    have e := DFunLike.congr_fun hk (toZ U n z)
    have hz : (bd U n).mkQ (toZ U n z) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,rfl⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hz,map_zero] at e
    exact e
  refine ⟨⟨c,hc⟩,?_⟩
  apply LinearMap.ext; intro t
  obtain ⟨z,rfl⟩ := (bd U n).mkQ_surjective t
  change ev U n c z.val = _
  rw [show ev U n c = k from (ev U n).apply_symm_apply _]
  exact DFunLike.congr_fun hk z

def universal (U : Level K) (n : ℕ) : HQ U n ≃ₗ[ℚ] dual (H U n) :=
  (Submodule.quotEquivOfEq _ _ (ker_pairing U n).symm).trans
    ((pairing U n).quotKerEquivOfSurjective (onto U n))

theorem universal_mk (c : cocycles U n) (z : Z U n) :
    universal U n ((boundaries U n).mkQ c) ((bd U n).mkQ z) = ev U n c.val z.val := rfl
end JSP1038.Period
