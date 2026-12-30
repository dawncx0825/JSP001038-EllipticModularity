import JSP1038.Components
import JSP1038.Contraction

/-! A complex at infinity gives a complex on every actual finite level.
The finite group acts by right translation, the rational group on the left. -/
noncomputable section
namespace JSP1038.Adelic.Sections
open CategoryTheory NumberField Components
open JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K]
abbrev Mod (K : Type) [Field K] := Rep.{0} ℂ (RationalGroup K)
variable (U : Level K) (M : Mod K)

def space : Submodule ℂ (Gf K → M) where
  carrier := {f | ∀ x y, x⁻¹ * y ∈ U.val → f x = f y}
  zero_mem' _ _ _ := rfl
  add_mem' a b x y h := by rw [Pi.add_apply,Pi.add_apply,a x y h,b x y h]
  smul_mem' r _ a x y h := by rw [Pi.smul_apply,Pi.smul_apply,a x y h]

def act (γ : RationalGroup K) : Module.End ℂ (space U M) where
  toFun f := ⟨fun x => M.ρ γ (f.val ((diagonal γ⁻¹).1 * x)), by
    intro x y h
    exact congrArg (M.ρ γ) (f.property _ _ (show ((diagonal γ⁻¹).1 * x)⁻¹ * ((diagonal γ⁻¹).1 * y) ∈ U.val by
      simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h))⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

def rho : Representation ℂ (RationalGroup K) (space U M) where
  toFun := act U M
  map_one' := by
    ext f : 1
    apply Subtype.ext
    funext x
    change M.ρ 1 (f.val ((diagonal (1 : RationalGroup K)⁻¹).1 * x)) = f.val x
    rw [inv_one,diag_one,Prod.fst_one,one_mul,map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change M.ρ (g*h) (f.val ((diagonal (g*h)⁻¹).1 * x)) =
      M.ρ g (M.ρ h (f.val ((diagonal h⁻¹).1 * ((diagonal g⁻¹).1 * x))))
    rw [map_mul,mul_inv_rev,diag_mul,Prod.fst_mul,mul_assoc]; rfl

abbrev sectionRep := Rep.of (rho U M)

variable {M} {N : Mod K}
def applyMap (f : M ⟶ N) : sectionRep U M ⟶ sectionRep U N :=
  Rep.ofHom ⟨{
    toFun := fun v => ⟨fun x => f.hom (v.val x),fun x y e => congrArg f.hom (v.property x y e)⟩
    map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul _ _ _)},
    fun γ => LinearMap.ext fun v =>
      Subtype.ext (funext fun x => Rep.hom_comm_apply f γ (v.val ((diagonal γ⁻¹).1 * x)))⟩

theorem exact_sections {P : Mod K} (f : M ⟶ N) (d : N ⟶ P)
    (h : ∀ x, d.hom x = 0 → x ∈ Set.range f.hom)
    (v : sectionRep U N) (e : (applyMap U d).hom v = 0) :
    v ∈ Set.range (applyMap U f).hom := by
  have a (x : Gf K) : d.hom (v.val x) = 0 := congrFun (congrArg Subtype.val e) x
  let g (y : LinearMap.ker d.hom.toLinearMap) := (h y.val y.property).choose
  let t (x : Gf K) : LinearMap.ker d.hom.toLinearMap := ⟨v.val x,a x⟩
  refine ⟨⟨fun x => g (t x),fun x y k => congrArg g (Subtype.ext (v.property x y k))⟩,?_⟩
  exact Subtype.ext (funext fun x => (h _ (a x)).choose_spec)

variable {U} {L : Level K} (M)
def pull (g : Gf K) (a : Fits U L g) : sectionRep U M ⟶ sectionRep L M :=
  Rep.ofHom ⟨{
    toFun := fun v => ⟨fun x => v.val (x * g),fun x y e => v.property _ _ (by
      rw [mul_inv_rev,mul_assoc,← mul_assoc x⁻¹,← mul_assoc]
      exact a _ e)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl},fun γ => by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      funext x
      exact congrArg (fun y => M.ρ γ (v.val y)) (mul_assoc (diagonal γ⁻¹).1 x g).symm⟩

/-- Only the complex at infinity. Higher exactness is the Poincaré lemma
on each component. Degree zero uses the actual orientation characters. -/
structure ArchComplex (K : Type) [Field K] [NumberField K] where
  X : ℕ → Mod K
  d : ∀ k, X k ⟶ X (k+1)
  sq : ∀ k v, (d (k+1)).hom ((d k).hom v) = 0
  poincare : ∀ k v, (d (k+1)).hom v = 0 → v ∈ Set.range (d k).hom
  ev : X 0 →ₗ[ℂ] (Gi K → ℂ)
  inj : Function.Injective ev
  left : ∀ γ v x, ev ((X 0).ρ γ v) x = ev v ((diagonal γ⁻¹).2 * x)
  kernel : ∀ v, (d 0).hom v = 0 → ∀ x y, (∀ u, Gram.orient u x = Gram.orient u y) →
    ev v x = ev v y
  constants : ∀ f : Gi K → ℂ, (∀ x y, (∀ u, Gram.orient u x = Gram.orient u y) →
    f x = f y) → ∃ v, (d 0).hom v = 0 ∧ ev v = f

end JSP1038.Adelic.Sections
