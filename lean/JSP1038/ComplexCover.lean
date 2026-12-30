import JSP1038.FreeCover

/-! Complex-valued singular cochains, with the full space of functions on
the components as augmentation. The face-pairing argument is adapted from
Mathlib (Riou, Topaz, Commelin), as in Singular.lean. See SOURCES.md. -/
noncomputable section
namespace JSP1038
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [NumberField K] {Γ : Type} [Group Γ]
variable {U L : Level K} {n : ℕ}

abbrev ComplexCochains (X : TopCat.{0}) (n : ℕ) := (Simplex n ⟶ X) → ℂ

def deltaC {X : TopCat.{0}} {n : ℕ} (a : ComplexCochains X n) : ComplexCochains X (n+1) :=
  fun s => ∑ i : Fin (n+2), (-1 : ℂ)^i.val * a (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ s)

theorem deltaC_sq {X : TopCat.{0}} (a : ComplexCochains X n) : deltaC (deltaC a) = 0 := by
  funext s
  change deltaC (deltaC a) s = 0
  unfold deltaC
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := {p : P | p.2.val ≤ p.1.val}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let f : ∀ p : P, p ∈ S → P := fun p h =>
    (p.2.castLT (lt_of_le_of_lt (Finset.mem_filter.mp h).2 p.1.isLt), p.1.succ)
  apply Finset.sum_bij f
  · intro p hp
    simp [S, f, Finset.compl_filter] at hp ⊢
    omega
  · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
    rw [Prod.mk_inj]
    exact ⟨by simpa [f] using! congr_arg Prod.snd e,
      by simpa [f, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst e)⟩
  · rintro ⟨i,j⟩ h
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at h
    have ne : j ≠ 0 := by rintro rfl; simp at h
    refine ⟨(j.pred ne,i.castSucc), ?_, ?_⟩
    · simpa [S] using! Nat.le_sub_one_of_lt h
    · simp only [f, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i,j⟩ h
    have hj : j ≤ i.castSucc := (Finset.mem_filter.mp h).2
    simp only [f, Fin.val_castLT, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_neg,
      ← Category.assoc, ← Functor.map_comp, SimplexCategory.δ_comp_δ'' hj]
    exact mul_left_comm _ _ _

theorem Cones.exactC {X : TopCat.{0}} (C : Cones X)
    (v : ComplexCochains X (n+1)) (h : deltaC v = 0) :
    deltaC (fun s : Simplex n ⟶ X => v (C.cone n s)) = v := by
  funext s
  have e : deltaC v (C.cone (n+1) s) = 0 := congrFun h _
  unfold deltaC at e ⊢
  rw [Fin.sum_univ_succ] at e
  simp only [Fin.val_zero, pow_zero, one_mul, C.base, Fin.val_succ, C.side,
    pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e).symm

namespace FreeCover
variable (C : FreeCover Γ U)

abbrev baseRepC (Γ : Type) [Group Γ] (U : Level K) (n : ℕ) :=
  Rep.trivial ℂ (⊥ : Subgroup Γ) (Sing U n → ℂ)
abbrev stageRepC (Γ : Type) [Group Γ] (U : Level K) (n : ℕ) :=
  Rep.coind (⊥ : Subgroup Γ).subtype (baseRepC Γ U n)

theorem acC (j : ℕ) (x : groupCohomology (stageRepC Γ U n) (j+1)) : x = 0 := by
  have iz := (isZero_groupCohomology_succ_of_subsingleton
    (baseRepC Γ U n) j).of_iso (groupCohomology.coindIso (baseRepC Γ U n) (j+1))
  exact (ModuleCat.subsingleton_of_isZero iz).elim x 0

def coordsC (n : ℕ) : (stageRepC Γ U n : Type) ≃ₗ[ℂ] ComplexCochains C.X n where
  toFun v s := v.val ((C.label n).symm s).1 ((C.label n).symm s).2
  invFun f := ⟨fun g s => f (C.label n (g,s)), by
    intro g h
    rw [Subsingleton.elim g 1,map_one,one_mul,map_one]
    rfl⟩
  left_inv v := by
    apply Subtype.ext
    funext g s
    simp
  right_inv f := by funext s; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_labelC (v : stageRepC Γ U n) (g : Γ) (s : Sing U n) :
    C.coordsC n v (C.label n (g,s)) = v.val g s := by simp [coordsC]

theorem actionC (n : ℕ) (g : Γ) (v : stageRepC Γ U n) (s : Simplex n ⟶ C.X) :
    C.coordsC n ((stageRepC Γ U n).ρ g v) s = C.coordsC n v (s ≫ C.deck g) := by
  obtain ⟨⟨h,t⟩,rfl⟩ := (C.label n).surjective s
  have e : C.label n (h,t) ≫ C.deck g = C.label n (h*g,t) := by
    change (C.lift t ≫ C.deck h) ≫ C.deck g = C.lift t ≫ C.deck (h*g)
    rw [C.mul,Category.assoc]
  rw [e,C.coord_labelC,C.coord_labelC]
  rfl


def dLinC (n : ℕ) : (stageRepC Γ U n : Type) →ₗ[ℂ] (stageRepC Γ U (n+1) : Type) where
  toFun v := (C.coordsC (n+1)).symm (deltaC (C.coordsC n v))
  map_add' x y := by
    rw [← map_add (C.coordsC (n+1)).symm, map_add]
    apply congrArg
    funext s
    simp [deltaC,mul_add,Finset.sum_add_distrib]
  map_smul' r v := by
    rw [RingHom.id_apply,← map_smul (C.coordsC (n+1)).symm, map_smul]
    apply congrArg
    funext s
    simp only [deltaC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem dLin_specC (n : ℕ) (v : stageRepC Γ U n) :
    C.coordsC (n+1) (C.dLinC n v) = deltaC (C.coordsC n v) :=
  LinearEquiv.apply_symm_apply _ _

def diffC (n : ℕ) : stageRepC Γ U n ⟶ stageRepC Γ U (n+1) :=
  Rep.ofHom ⟨C.dLinC n,fun g => by
    apply LinearMap.ext
    intro v
    apply (C.coordsC (n+1)).injective
    funext s
    simp only [LinearMap.comp_apply,C.dLin_specC,C.actionC,deltaC,Category.assoc]⟩

theorem d_specC (n : ℕ) (v : stageRepC Γ U n) :
    C.coordsC (n+1) ((C.diffC n).hom v) = deltaC (C.coordsC n v) := C.dLin_specC n v

abbrev resolutionC : AcyclicResolution₂ ℂ Γ where
  M := kerRep (C.diffC 0)
  X := stageRepC Γ U
  d := C.diffC
  e := kerIncl (C.diffC 0)
  sq k v := by
    apply (C.coordsC _).injective
    rw [C.d_specC,C.d_specC,deltaC_sq,map_zero]
  inj := kerIncl_inj _
  ex0 v := ⟨kerIncl_range _ _,by rintro ⟨z,rfl⟩; exact kerIncl_zero _ z⟩
  ex k v h := by
    have e := congrArg (C.coordsC _) h
    rw [C.d_specC,map_zero] at e
    refine ⟨(C.coordsC k).symm (fun s => C.coordsC _ v (C.cones.cone k s)),?_⟩
    apply (C.coordsC _).injective
    rw [C.d_specC, LinearEquiv.apply_symm_apply]
    exact C.cones.exactC _ e
  ac _ _ x := acC _ x


abbrev Co (U : Level K) (n : ℕ) := Sing U n → ℂ

def upC (n : ℕ) : Co U n →ₗ[ℂ] C.resolutionC.X n :=
  (C.coordsC n).symm.toLinearMap.comp
    ({ toFun := fun a s => a (s ≫ C.p)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Co U n →ₗ[ℂ] ComplexCochains C.X n)

theorem upC_apply (a : Co U n) (s : Simplex n ⟶ C.X) :
    C.coordsC n (C.upC n a) s = a (s ≫ C.p) := by simp [upC]

theorem upC_inj (n : ℕ) : Function.Injective (C.upC n) := by
  intro x y h
  funext s
  rw [← C.lift_spec s,← C.upC_apply x,← C.upC_apply y,h]

theorem fixedC (v : C.resolutionC.X n) :
    (∀ g, (C.resolutionC.X n).ρ g v = v) ↔ v ∈ Set.range (C.upC n) := by
  constructor
  · intro h
    refine ⟨fun s => C.coordsC n v (C.lift s),(C.coordsC n).injective ?_⟩
    funext t
    obtain ⟨⟨g,s⟩,rfl⟩ := (C.label n).surjective t
    change C.coordsC n _ (C.lift s ≫ C.deck g) = C.coordsC n v (C.lift s ≫ C.deck g)
    have hg : (stageRepC Γ U n).ρ g v = v := h g
    rw [C.upC_apply,Category.assoc,C.over,C.lift_spec,← C.actionC,hg]
  · rintro ⟨x,rfl⟩ g
    apply (C.coordsC n).injective
    funext s
    change C.coordsC n ((stageRepC Γ U n).ρ g (C.upC n x)) s = _
    rw [C.actionC,C.upC_apply,C.upC_apply,Category.assoc,C.over]

theorem chainC (a : Co U n) :
    (C.resolutionC.d n).hom (C.upC n a) = C.upC (n+1) (deltaC (X := TopCat.of (Y U)) a) := by
  apply (C.coordsC _).injective
  funext s
  change C.coordsC _ ((C.diffC n).hom (C.upC n a)) s = _
  rw [C.d_specC,C.upC_apply]
  simp only [deltaC,C.upC_apply,Category.assoc]
end FreeCover
end JSP1038
