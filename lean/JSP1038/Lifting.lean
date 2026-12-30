import JSP1038.Assembly
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Descent from a cover. The simplex homeomorphism below is adapted from
constantterm/gln, FiniteSimplicialSets.lean 25–31. See SOURCES.md and GLN-LICENSE. -/
noncomputable section
namespace JSP1038
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 900000
variable {K : Type} [Field K] [NumberField K] {Γ : Type} [Group Γ]
variable {U L : Level K} {n : ℕ}

def barycentric (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem convex_barycentric (n : ℕ) : Convex ℝ (barycentric n) := by
  intro x hx y hy a b ha hb h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,hx.2,hy.2,mul_one,h]

def simplexHomeo (n : ℕ) : (Simplex n : Type) ≃ₜ barycentric n :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph.trans
    (.setCongr (t := barycentric n) (Set.ext fun f =>
      ⟨by rintro ⟨t,rfl⟩; exact ⟨t.nonneg, by simp⟩,
       fun h => ⟨⟨Finsupp.equivFunOnFinite.symm f,h.1,by simpa [Finsupp.sum_fintype] using h.2⟩,rfl⟩⟩))

theorem simplex_lifts {X : TopCat.{0}} (p : X ⟶ TopCat.of (Y U))
    (cov : IsCoveringMap p) (sur : Function.Surjective p) (n : ℕ) :
    Function.Surjective (fun s : Simplex n ⟶ X => s ≫ p) := by
  have := (convex_barycentric n).contractibleSpace
    ⟨_, ((simplexHomeo n) (Classical.arbitrary _)).property⟩
  have := (convex_barycentric n).locallyPathConnectedSpace
  have := (simplexHomeo n).contractibleSpace
  have := (simplexHomeo n).symm.locallyPathConnectedSpace
  intro σ
  let a : Simplex n := Classical.arbitrary _
  obtain ⟨b,hb⟩ := sur (σ a)
  obtain ⟨F,⟨_,e⟩,_⟩ := cov.existsUnique_continuousMap_lifts σ.hom a b hb
  exact ⟨TopCat.ofHom F,TopCat.ext (fun x => congrFun e x)⟩

/-- The group action convention uses the inverse deck transformation for
pullback of functions. No freeness or choice of global section is assumed here. -/
structure SingularCover (Γ : Type) [Group Γ] (U : Level K) where
  X : TopCat.{0}
  p : X ⟶ TopCat.of (Y U)
  cov : IsCoveringMap p
  sur : Function.Surjective p
  deck : Γ → (X ⟶ X)
  over : ∀ γ, deck γ ≫ p = p
  trans : ∀ x y, p x = p y → ∃ γ, deck γ x = y
  R : AcyclicResolution₂ ℚ Γ
  coords : ∀ n, R.X n ≃ₗ[ℚ] ((Simplex n ⟶ X) → ℚ)
  action : ∀ n γ v s, coords n ((R.X n).ρ γ v) s = coords n v (s ≫ deck γ)
  differential : ∀ n v s, coords (n+1) ((R.d n).hom v) s =
    ∑ i : Fin (n+2), (-1 : ℚ)^i.val * coords n v (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ s)

namespace SingularCover
variable (C : SingularCover Γ U)

def upstairs (n : ℕ) : Cochain U n →ₗ[ℚ] C.R.X n :=
  (C.coords n).symm.toLinearMap.comp
    ({ toFun := fun a s => a (s ≫ C.p)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Cochain U n →ₗ[ℚ] ((Simplex n ⟶ C.X) → ℚ))

theorem coord_up (a : Cochain U n) (s : Simplex n ⟶ C.X) :
    C.coords n (C.upstairs n a) s = a (s ≫ C.p) := by
  simp [upstairs]

theorem deck_lifts (s t : Simplex n ⟶ C.X) (e : s ≫ C.p = t ≫ C.p) :
    ∃ γ, s ≫ C.deck γ = t := by
  let x : Simplex n := Classical.arbitrary _
  obtain ⟨γ,hγ⟩ := C.trans (s x) (t x) (CategoryTheory.congr_fun e x)
  refine ⟨γ, TopCat.ext ?_⟩
  have he : (s ≫ C.deck γ) ≫ C.p = t ≫ C.p := by rw [Category.assoc,C.over,e]
  have eq := C.cov.eq_of_comp_eq (s ≫ C.deck γ).hom.continuous t.hom.continuous
    (funext (fun a => CategoryTheory.congr_fun he a)) x hγ
  exact fun a => congrFun eq a

theorem fixed_iff (v : C.R.X n) :
    (∀ γ, (C.R.X n).ρ γ v = v) ↔ v ∈ Set.range (C.upstairs n) := by
  constructor
  · intro hv
    choose r hr using simplex_lifts C.p C.cov C.sur n
    refine ⟨fun σ => C.coords n v (r σ), (C.coords n).injective ?_⟩
    funext s
    rw [C.coord_up]
    obtain ⟨γ,e⟩ := C.deck_lifts s (r (s ≫ C.p)) (hr _).symm
    rw [← e,← C.action,hv]
  · rintro ⟨a,rfl⟩ γ
    apply (C.coords n).injective
    funext s
    rw [C.action,C.coord_up,C.coord_up,Category.assoc,C.over]

def model : CoverModel Γ U where
  R := C.R
  up := C.upstairs
  inj n := by
    intro x y h
    funext σ
    obtain ⟨s,rfl⟩ := simplex_lifts C.p C.cov C.sur n σ
    rw [← C.coord_up x s,← C.coord_up y s,h]
  fixed _ v := C.fixed_iff v
  chain n x := by
    apply (C.coords (n+1)).injective
    funext s
    rw [C.differential,C.coord_up]
    change _ = coboundary x (s ≫ C.p)
    simp only [coboundary,C.coord_up,Category.assoc]


variable {C} {D : SingularCover Γ L} {p : TopCat.of (Y L) ⟶ TopCat.of (Y U)}

/-- A map of covers and its pullback on the two resolutions. -/
structure LiftOf (C : SingularCover Γ U) (D : SingularCover Γ L)
    (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) where
  top : D.X ⟶ C.X
  square : top ≫ C.p = D.p ≫ p
  morphism : AcyclicResolution₂.Mor C.R D.R
  coords : ∀ n v s, D.coords n ((morphism.f n).hom v) s = C.coords n v (s ≫ top)

def LiftOf.above (f : LiftOf C D p) : CoverModel.Above C.model D.model p where
  F := f.morphism
  pull n x := by
    apply (D.coords n).injective
    funext s
    change D.coords n ((f.morphism.f n).hom (C.upstairs n x)) s =
      D.coords n (D.upstairs n (pullC p x)) s
    rw [f.coords,C.coord_up,D.coord_up,Category.assoc,f.square]
    simp only [pullC,Category.assoc]

end SingularCover

structure GeometricTower (K : Type) [Field K] [NumberField K] where
  good : Level K → Prop
  cofinal : ∀ U : Level K, ∃ L, good L ∧ L.val ≤ U.val
  cover : ∀ U, good U → SingularCover (RationalGroup K) U
  lift : ∀ U L hu hl g (a : Fits U L g),
    SingularCover.LiftOf (cover U hu) (cover L hl) (rightMap g a)

def GeometricTower.toCoverTower (T : GeometricTower K) : CoverTower K where
  good := T.good
  cofinal := T.cofinal
  model U h := (T.cover U h).model
  transport U L hu hl g a := (T.lift U L hu hl g a).above

theorem total_of_singular_cover {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Gf K) V} (T : GeometricTower K)
    (D : GroupClasses T.toCoverTower π (bottomDegree K)) :
    Embeds π (totalAction K) :=
  total_of_group_classes D
end JSP1038
