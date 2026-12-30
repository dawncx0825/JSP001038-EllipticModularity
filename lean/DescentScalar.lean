import DescentRestriction

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

def BoundedOverlap (W : Cutoff U) : Prop :=
  ∃ (A : Finset (Gf K)) (L : Finset (RationalGroup K)), ∀ x : G K,
    W.w (Adelic.mk U x) ≠ 0 →
    (∃ y ∈ A, y⁻¹ * x.1 ∈ U.val) ∧
    ∀ g : RationalGroup K, W.w (g⁻¹ • Adelic.mk U x) ≠ 0 → g ∈ L

theorem recenter (t : Tuples (RationalGroup K) (p+1)) (x : G K) (h : active W t x) :
    W.w (Adelic.mk U (JSP1038.diagonal (t 0)⁻¹ * x)) ≠ 0 ∧
    active W (fun i => (t 0)⁻¹ * t i) (JSP1038.diagonal (t 0)⁻¹ * x) := by
  constructor
  · rw [← act_mk]; exact h 0
  intro i
  rw [← act_mk,mul_inv_rev,inv_inv,smul_smul,mul_assoc,mul_inv_cancel,mul_one]
  exact h i

def readScalar (U : Level K) (y : Gf K) (x : Gi K) : SForm w U 0 →ₗ[ℂ] ℂ where
  toFun v := (archComplex w).ev (v.val y) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem detect_scalar (r : RegularCut w W) (v : SForm w U 0)
    (a : (applyMap U ((archComplex w).d 0)).hom v = 0)
    (y : Gf K) (b : G K) (hy : y⁻¹ * b.1 ∈ U.val)
    (h : readScalar w U y (sectionAt w (tag b.2) 0) v = 0) :
    (chart w W r 0).ev v b = 0 := by
  have k : ((archComplex w).d 0).hom (v.val y) = 0 := congrFun (congrArg Subtype.val a) y
  have z : (archComplex w).ev (v.val y) b.2 = 0 := by
    refine ((archComplex w).kernel _ k _ (sectionAt w (tag b.2) 0) ?_).trans h
    exact fun i => congrFun (congrArg Subtype.val (tag_section w (tag b.2) 0).symm) i
  rw [show b = (b.1,b.2) from rfl,← SliceChart.right _ _ _ _ hy]
  change readAt w 0 (v.val y) b.2 = 0
  apply ContinuousAlternatingMap.ext
  intro f
  change ((v.val y : Family w 0) (tag b.2)).val (position w b.2) (forward w b.2 ∘ f) = 0
  rw [show forward w b.2 ∘ f = 0 from Subsingleton.elim _ _]
  exact z

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.recenter
#print axioms JSP1038.Flat.Triangle.detect_scalar
