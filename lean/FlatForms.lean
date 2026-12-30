import ArtinConjecture.SolubleLayers.AutomorphicForms.PoincareLemma.StarAlgebraForms.StarShaped

/-! Smooth forms on an open star-shaped domain. We use the zero extension
only to fix representatives. Every derivative is computed inside the domain. -/
noncomputable section
namespace JSP1038.Flat
open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Domain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  op : IsOpen U
  origin : (0 : E) ∈ U
  radial : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U

abbrev Coeff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℂ

namespace Domain
variable (C : Domain E) {n : ℕ}

def forms (n : ℕ) : Submodule ℂ (E → Coeff E n) where
  carrier := {a | (∀ x ∈ C.U, ContDiffAt ℝ ∞ a x) ∧ ∀ x ∉ C.U, a x = 0}
  zero_mem' := ⟨fun _ _ => contDiffAt_const,fun _ _ => rfl⟩
  add_mem' a b := ⟨fun x h => (a.1 x h).add (b.1 x h),fun x h => by
    rw [Pi.add_apply,a.2 x h,b.2 x h,add_zero]⟩
  smul_mem' c _ a := ⟨fun x h => (a.1 x h).const_smul c,fun x h => by
    rw [Pi.smul_apply,a.2 x h]; apply ContinuousAlternatingMap.ext; intro v; exact mul_zero c⟩

theorem eq_inside {a b : C.forms n} (h : ∀ x ∈ C.U, a.val x = b.val x) : a = b := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ C.U
  · exact h x hx
  · exact (a.property.2 _ hx).trans (b.property.2 _ hx).symm

def restrict (a : E → Coeff E n) (h : ∀ x ∈ C.U, ContDiffAt ℝ ∞ a x) : C.forms n :=
  ⟨C.U.indicator a,fun x hx => (h x hx).congr_of_eventuallyEq (by
    filter_upwards [C.op.mem_nhds hx] with y hy
    exact indicator_of_mem hy a),fun _ hx => indicator_of_notMem hx a⟩

theorem restrict_eval (a : E → Coeff E n) (h) {x : E} (hx : x ∈ C.U) :
    (C.restrict a h).val x = a x := indicator_of_mem hx a

theorem smooth_d (a : C.forms n) (x : E) (hx : x ∈ C.U) :
    ContDiffAt ℝ ∞ (extDeriv a.val) x := by
  exact (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.contDiffAt.comp x
    ((a.property.1 x hx).fderiv_right (m := ∞) (by simp))

def d (n : ℕ) : C.forms n →ₗ[ℂ] C.forms (n+1) where
  toFun a := C.restrict _ (C.smooth_d a)
  map_add' a b := by
    apply C.eq_inside
    intro x hx
    change (C.restrict _ (C.smooth_d (a+b))).val x =
      (C.restrict _ (C.smooth_d a)).val x + (C.restrict _ (C.smooth_d b)).val x
    rw [restrict_eval _ _ _ hx,restrict_eval _ _ _ hx,restrict_eval _ _ _ hx]
    exact extDeriv_add ((a.property.1 x hx).differentiableAt (by simp))
      ((b.property.1 x hx).differentiableAt (by simp))
  map_smul' c a := by
    apply C.eq_inside
    intro x hx
    change (C.restrict _ (C.smooth_d (c • a))).val x = c • (C.restrict _ (C.smooth_d a)).val x
    rw [restrict_eval _ _ _ hx,restrict_eval _ _ _ hx]
    change extDeriv (c • a.val) x = _
    rw [extDeriv, fderiv_const_smul ((a.property.1 x hx).differentiableAt (by simp)),
      alternatizeUncurryFin_smul]
    rfl

theorem d_eval (a : C.forms n) {x : E} (hx : x ∈ C.U) :
    (C.d n a).val x = extDeriv a.val x := C.restrict_eval _ (C.smooth_d a) hx

end Domain
end JSP1038.Flat
#print axioms JSP1038.Flat.Domain.d_eval
