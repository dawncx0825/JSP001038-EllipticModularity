import JSP1038.Density
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.KrullDimension

noncomputable section
open CategoryTheory AlgebraicGeometry MonObj Matrix Module
namespace JSP1038
set_option maxHeartbeats 1600000

variable {K : Type} [Field K]
/-- Elliptic curves in the one-dimensional abelian variety convention.
The group object includes the marked identity. -/
structure Curve (K : Type) [Field K] where
  X : Over (Spec (.of K))
  [group : GrpObj X]
  [proper : IsProper X.hom]
  [integral : GeometricallyIntegral X.hom]
  dimension : topologicalKrullDim X.left = 1

attribute [instance] Curve.group Curve.proper Curve.integral

/-- All *K*-group maps are integer multiples of the identity. -/
def integralEnd (E : Curve K) := ∀ φ : E.X ⟶ E.X, IsMonHom φ → ∃ m : ℤ, φ = (𝟙 E.X)^m

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}
variable {P : Type} [Group P]
local notation "T" => Fin n → k

theorem unique_lift (p : Multiplicative (T) →* P)
    (ker : ∀ x, p (.ofAdd x) = 1 ↔ ∀ i, ‖x i‖ ≤ 1)
    (u v : End k (T)) (h : ∀ x, p (.ofAdd (u x)) = p (.ofAdd (v x))) : u = v := by
  obtain ⟨t,ht⟩ := NormedField.exists_one_lt_norm k
  apply LinearMap.ext; intro x; funext i
  by_contra ne
  let c := t / (u x i - v x i)
  have hz : p (.ofAdd ((u-v) (c • x))) = 1 := by
    change p (.ofAdd (u (c • x)) / .ofAdd (v (c • x))) = 1
    rw [map_div, h, div_self']
  have hb := (ker _).mp hz i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.sub_apply, Pi.sub_apply,
      show c * (u x i - v x i) = t from div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] at hb
  exact ht.not_ge hb

variable {S : Over (Spec (.of K))} {Γ L : Type} [Group Γ] [Field L]
theorem curve_dual_absolute (E : Curve K) (endK : integralEnd E)
    (p : Multiplicative (T) →* (S ⟶ E.X))
    (ker : ∀ x, p (.ofAdd x) = 1 ↔ ∀ i, ‖x i‖ ≤ 1)
    (ρ : Representation k Γ (T)) (ss : ρ.IsSemisimpleRepresentation)
    (tate : ∀ u : End k (T), (∀ g, Commute (ρ g) u) →
      u ∈ Submodule.span k {f : End k (T) | ∃ φ : E.X ⟶ E.X, IsMonHom φ ∧
        ∀ a, p (.ofAdd a) ≫ φ = p (.ofAdd (f a))})
    (emb : k →+* L) (W : Submodule L (Fin n → L))
    (stable : ∀ g : Γ, ∀ x ∈ W, ((LinearMap.toMatrix' (ρ g⁻¹)).map emb)ᵀ *ᵥ x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine dual_absolute ρ ss (fun u hu => ?_) emb W stable
  have hspan := tate u hu
  clear hu
  induction hspan using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨φ,hφ,hf⟩ := hf
    obtain ⟨m,rfl⟩ := endK φ hφ
    have eq : f = (m : k) • (LinearMap.id : End k (T)) := by
      apply unique_lift p ker
      intro x
      rw [← hf, GrpObj.comp_zpow, Category.comp_id, LinearMap.smul_apply, LinearMap.id_apply,
        Int.cast_smul_eq_zsmul, ← map_zpow]
      rfl
    exact ⟨m,fun x => by rw [eq]; rfl⟩
  | zero => exact ⟨0, fun x => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨a,ha⟩ := ihf
    obtain ⟨b,hb⟩ := ihg
    exact ⟨a+b,fun x => by rw [LinearMap.add_apply,ha,hb,add_smul]⟩
  | smul a f _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨a*b,fun x => by rw [LinearMap.smul_apply,hb,mul_smul]⟩

end JSP1038
