import JSP1038.Lifting
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

/-! Construct the acyclic resolution from a principal covering with cones
on the individual components. The cones need not commute with the group. -/
noncomputable section
namespace JSP1038
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [NumberField K] {Γ : Type} [Group Γ]
variable {U L : Level K} {n : ℕ}

structure Cones (X : TopCat.{0}) where
  cone : ∀ n, (Simplex n ⟶ X) → (Simplex (n+1) ⟶ X)
  base : ∀ n s, SimplexCategory.toTop₀.map (SimplexCategory.δ 0) ≫ cone n s = s
  side : ∀ n (s : Simplex (n+1) ⟶ X) (i : Fin (n+2)),
    SimplexCategory.toTop₀.map (SimplexCategory.δ i.succ) ≫ cone (n+1) s =
      cone n (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ s)

theorem Cones.exact {X : TopCat.{0}} (C : Cones X)
    (v : AllCochains X (n+1)) (h : deltaX v = 0) :
    deltaX (fun s : Simplex n ⟶ X => v (C.cone n s)) = v := by
  funext s
  have e : deltaX v (C.cone (n+1) s) = 0 := congrFun h _
  unfold deltaX at e ⊢
  rw [Fin.sum_univ_succ] at e
  simp only [Fin.val_zero, pow_zero, one_mul, C.base, Fin.val_succ, C.side,
    pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e).symm

structure FreeCover (Γ : Type) [Group Γ] (U : Level K) where
  X : TopCat.{0}
  p : X ⟶ TopCat.of (Y U)
  cov : IsCoveringMap p
  sur : Function.Surjective p
  deck : Γ → (X ⟶ X)
  mul : ∀ g h, deck (g*h) = deck g ≫ deck h
  over : ∀ γ, deck γ ≫ p = p
  trans : ∀ x y, p x = p y → ∃ γ, deck γ x = y
  free : ∀ x, Function.Injective (fun g => deck g x)
  cones : Cones X

namespace FreeCover
variable (C : FreeCover Γ U)

def lift (s : Sing U n) : Simplex n ⟶ C.X :=
  (simplex_lifts C.p C.cov C.sur n s).choose

theorem lift_spec (s : Sing U n) : C.lift s ≫ C.p = s :=
  (simplex_lifts C.p C.cov C.sur n s).choose_spec

def label (n : ℕ) : Γ × Sing U n ≃ (Simplex n ⟶ C.X) :=
  Equiv.ofBijective (fun a => C.lift a.2 ≫ C.deck a.1) (by
    constructor
    · rintro ⟨g,s⟩ ⟨h,t⟩ e
      change C.lift s ≫ C.deck g = C.lift t ≫ C.deck h at e
      have et := congrArg (fun f => f ≫ C.p) e
      simp only [Category.assoc,C.over,C.lift_spec] at et
      subst t
      let x : Simplex n := Classical.arbitrary _
      have eg : g = h := C.free (C.lift s x) (CategoryTheory.congr_fun e x)
      rw [eg]
    · intro s
      let x : Simplex n := Classical.arbitrary _
      let t := C.lift (s ≫ C.p)
      have e : t ≫ C.p = s ≫ C.p := C.lift_spec _
      obtain ⟨g,hg⟩ := C.trans (t x) (s x) (CategoryTheory.congr_fun e x)
      refine ⟨(g,s ≫ C.p),TopCat.ext ?_⟩
      have eq : (t ≫ C.deck g) ≫ C.p = s ≫ C.p := by rw [Category.assoc,C.over,e]
      exact fun a => congrFun (C.cov.eq_of_comp_eq (t ≫ C.deck g).hom.continuous
        s.hom.continuous (funext fun b => CategoryTheory.congr_fun eq b) x hg) a)

abbrev baseRep (Γ : Type) [Group Γ] (U : Level K) (n : ℕ) :=
  Rep.trivial ℚ (⊥ : Subgroup Γ) (Cochain U n)
abbrev stageRep (Γ : Type) [Group Γ] (U : Level K) (n : ℕ) :=
  Rep.coind (⊥ : Subgroup Γ).subtype (baseRep Γ U n)

theorem ac (j : ℕ) (x : groupCohomology (stageRep Γ U n) (j+1)) : x = 0 := by
  have iz := (isZero_groupCohomology_succ_of_subsingleton
    (baseRep Γ U n) j).of_iso (groupCohomology.coindIso (baseRep Γ U n) (j+1))
  exact (ModuleCat.subsingleton_of_isZero iz).elim x 0

def coords (n : ℕ) : (stageRep Γ U n : Type) ≃ₗ[ℚ] AllCochains C.X n where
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

theorem coord_label (v : stageRep Γ U n) (g : Γ) (s : Sing U n) :
    C.coords n v (C.label n (g,s)) = v.val g s := by simp [coords]

theorem action (n : ℕ) (g : Γ) (v : stageRep Γ U n) (s : Simplex n ⟶ C.X) :
    C.coords n ((stageRep Γ U n).ρ g v) s = C.coords n v (s ≫ C.deck g) := by
  obtain ⟨⟨h,t⟩,rfl⟩ := (C.label n).surjective s
  have e : C.label n (h,t) ≫ C.deck g = C.label n (h*g,t) := by
    change (C.lift t ≫ C.deck h) ≫ C.deck g = C.lift t ≫ C.deck (h*g)
    rw [C.mul,Category.assoc]
  rw [e,C.coord_label,C.coord_label]
  rfl


def dLin (n : ℕ) : (stageRep Γ U n : Type) →ₗ[ℚ] (stageRep Γ U (n+1) : Type) where
  toFun v := (C.coords (n+1)).symm (deltaX (C.coords n v))
  map_add' x y := by
    rw [← map_add (C.coords (n+1)).symm, map_add]
    apply congrArg
    funext s
    simp [deltaX,mul_add,Finset.sum_add_distrib]
  map_smul' r v := by
    rw [RingHom.id_apply,← map_smul (C.coords (n+1)).symm, map_smul]
    apply congrArg
    funext s
    simp only [deltaX, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem dLin_spec (n : ℕ) (v : stageRep Γ U n) :
    C.coords (n+1) (C.dLin n v) = deltaX (C.coords n v) :=
  LinearEquiv.apply_symm_apply _ _

def d (n : ℕ) : stageRep Γ U n ⟶ stageRep Γ U (n+1) :=
  Rep.ofHom ⟨C.dLin n,fun g => by
    apply LinearMap.ext
    intro v
    apply (C.coords (n+1)).injective
    funext s
    simp only [LinearMap.comp_apply,C.dLin_spec,C.action,deltaX,Category.assoc]⟩

theorem d_spec (n : ℕ) (v : stageRep Γ U n) :
    C.coords (n+1) ((C.d n).hom v) = deltaX (C.coords n v) := C.dLin_spec n v

def resolution : AcyclicResolution₂ ℚ Γ where
  M := kerRep (C.d 0)
  X := stageRep Γ U
  d := C.d
  e := kerIncl (C.d 0)
  sq k v := by
    apply (C.coords _).injective
    rw [C.d_spec,C.d_spec,deltaX_sq,map_zero]
  inj := kerIncl_inj _
  ex0 v := ⟨kerIncl_range _ _,by rintro ⟨z,rfl⟩; exact kerIncl_zero _ z⟩
  ex k v h := by
    have e := congrArg (C.coords _) h
    rw [C.d_spec,map_zero] at e
    refine ⟨(C.coords k).symm (fun s => C.coords _ v (C.cones.cone k s)),?_⟩
    apply (C.coords _).injective
    rw [C.d_spec, LinearEquiv.apply_symm_apply]
    exact C.cones.exact _ e
  ac _ _ x := ac _ x

def singular : SingularCover Γ U where
  X := C.X
  p := C.p
  cov := C.cov
  sur := C.sur
  deck := C.deck
  over := C.over
  trans := C.trans
  R := C.resolution
  coords := C.coords
  action := C.action
  differential n v s := congrFun (C.d_spec n v) s


variable {C} {D : FreeCover Γ L} {p : TopCat.of (Y L) ⟶ TopCat.of (Y U)}
structure Lift (C : FreeCover Γ U) (D : FreeCover Γ L)
    (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) where
  top : D.X ⟶ C.X
  square : top ≫ C.p = D.p ≫ p
  equiv : ∀ g, D.deck g ≫ top = top ≫ C.deck g

namespace Lift
variable (f : Lift C D p)

def linear (n : ℕ) : (stageRep Γ U n : Type) →ₗ[ℚ] (stageRep Γ L n : Type) :=
  (D.coords n).symm.toLinearMap.comp
    ((LinearMap.funLeft ℚ ℚ (fun s : Simplex n ⟶ D.X => s ≫ f.top)).comp
      (C.coords n).toLinearMap)

theorem spec (n : ℕ) (v : stageRep Γ U n) (s : Simplex n ⟶ D.X) :
    D.coords n (f.linear n v) s = C.coords n v (s ≫ f.top) := by
  simp [linear]

def pull (n : ℕ) : stageRep Γ U n ⟶ stageRep Γ L n :=
  Rep.ofHom ⟨f.linear n,fun g => by
    apply LinearMap.ext
    intro v
    apply (D.coords n).injective
    funext s
    simp only [LinearMap.comp_apply,f.spec,C.action,D.action,Category.assoc,f.equiv]⟩

theorem pull_spec (n : ℕ) (v : stageRep Γ U n) (s : Simplex n ⟶ D.X) :
    D.coords n ((f.pull n).hom v) s = C.coords n v (s ≫ f.top) := f.spec n v s

theorem comm (n : ℕ) (v : stageRep Γ U n) :
    (f.pull (n+1)).hom ((C.d n).hom v) = (D.d n).hom ((f.pull n).hom v) := by
  apply (D.coords _).injective
  funext s
  simp only [f.pull_spec,C.d_spec,D.d_spec,deltaX,Category.assoc]

def mor : AcyclicResolution₂.Mor C.resolution D.resolution where
  f := f.pull
  fM := kerLift (D.d 0) (kerIncl (C.d 0) ≫ f.pull 0) (by
    intro m
    change kerRep (C.d 0) at m
    change (D.d 0).hom ((f.pull 0).hom ((kerIncl (C.d 0)).hom m)) = 0
    rw [← f.comm,kerIncl_zero,map_zero])
  comm := f.comm
  comm_e _ := rfl

def toLiftOf : SingularCover.LiftOf C.singular D.singular p where
  top := f.top
  square := f.square
  morphism := f.mor
  coords := f.pull_spec
end Lift
end FreeCover

structure FreeTower (K : Type) [Field K] [NumberField K] where
  good : Level K → Prop
  cofinal : ∀ U : Level K, ∃ L, good L ∧ L.val ≤ U.val
  cover : ∀ U, good U → FreeCover (RationalGroup K) U
  lift : ∀ U L hu hl g (a : Fits U L g),
    FreeCover.Lift (cover U hu) (cover L hl) (rightMap g a)

def FreeTower.geometric (T : FreeTower K) : GeometricTower K where
  good := T.good
  cofinal := T.cofinal
  cover U h := (T.cover U h).singular
  lift U L hu hl g a := (T.lift U L hu hl g a).toLiftOf

theorem bottom_of_free_tower {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Gf K) V} (T : FreeTower K)
    (D : GroupClasses T.geometric.toCoverTower (Copies π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  bottom_of_group_classes D
end JSP1038
