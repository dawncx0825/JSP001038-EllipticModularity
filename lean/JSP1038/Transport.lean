import JSP1038.Tower
open CategoryTheory Matrix
noncomputable section
namespace JSP1038
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] {U V : Level K}
variable (g : Gf K) (hv : ∀ u ∈ V.val, g⁻¹ * u * g ∈ U.val)
include hv in
theorem right_respects (x y : G K) (h : ident V x y) :
    point U (x * (g,1)) = point U (y * (g,1)) := by
  rcases h with ⟨a,b,hb,hi,rfl⟩
  apply Quot.sound
  refine ⟨a,(g⁻¹ * b.1 * g,b.2),hv _ hb,hi,?_⟩
  apply Prod.ext
  · simp only [Prod.fst_mul, mul_assoc, mul_inv_cancel_left]
  · simp only [Prod.snd_mul, mul_one]

def rightMap (hv : ∀ u ∈ V.val, g⁻¹ * u * g ∈ U.val) :
    TopCat.of (Y V) ⟶ TopCat.of (Y U) :=
  TopCat.ofHom ⟨Quot.lift (fun x => point U (x * (g,1))) (right_respects g hv),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.mul continuous_const))⟩

def pullC {n : ℕ} (p : TopCat.of (Y V) ⟶ TopCat.of (Y U)) (a : Cochain U n) :
    Cochain V n := fun s => a (s ≫ p)

theorem naturality {n : ℕ} (p : TopCat.of (Y V) ⟶ TopCat.of (Y U)) (a : Cochain U n) :
    coboundary (pullC p a) = pullC p (coboundary a) := by
  funext s
  simp only [coboundary, pullC, Category.assoc]

theorem closed_pull {n : ℕ} (p : TopCat.of (Y V) ⟶ TopCat.of (Y U)) (a : Cochain U n)
    (ha : coboundary a = 0) : coboundary (pullC p a) = 0 := by
  rw [naturality, ha]
  rfl

def cl (x : Generator K) : Tower K := (relations K).mkQ (gen x)

include hv in
theorem translate {n : ℕ} (a : Cochain U n) (ha : coboundary a = 0) :
    cl ⟨V,n,pullC (rightMap g hv) a,closed_pull _ _ ha⟩ =
      MonoidAlgebra.of ℂ (Gf K) g • cl ⟨U,n,a,ha⟩ := by
  unfold cl
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact Submodule.subset_span (Relation.pull g hv (rightMap g hv) (fun _ => rfl) a ha
    (closed_pull _ _ ha))

end JSP1038
