import JSP1038.FreeCover
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-! The simplex is the quotient of an interval times its opposite face.
This gives compatible cones for a contraction to a discrete set of points. -/
noncomputable section
open CategoryTheory Convexity Topology
open scoped unitInterval
namespace JSP1038.SimplexCone
set_option maxHeartbeats 1000000
abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n+1))
variable {n : ℕ}

def join (t : I) (x : D n) : D (n+1) where
  weights := Finsupp.equivFunOnFinite.symm (Fin.cons (1 - t.val) (fun i => t.val * x.weights i))
  nonneg := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using sub_nonneg.mpr t.property.2
    | succ j => simpa using mul_nonneg t.property.1 (x.weights_nonneg j)
  total := by simp [Finsupp.sum_fintype, Fin.sum_univ_succ, ← Finset.mul_sum]

@[simp] theorem first (t : I) (x : D n) : (join t x).weights 0 = 1 - t.val := by
  simp [join]

@[simp] theorem rest (t : I) (x : D n) (i : Fin (n+1)) :
    (join t x).weights i.succ = t.val * x.weights i := by simp [join]

def collapse (n : ℕ) : C(I × D n, D (n+1)) where
  toFun p := join p.1 p.2
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, first]; fun_prop
    | succ i => simp only [Function.comp_apply, rest]; fun_prop

theorem onto (n : ℕ) : Function.Surjective (collapse n) := by
  intro y
  let t : I := ⟨1 - y.weights 0, sub_nonneg.mpr (y.weights_apply_le_one 0),
    sub_le_self _ (y.weights_nonneg _)⟩
  have sum : ∑ i : Fin (n+1), y.weights i.succ = t.val := by
    have h := y.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    exact eq_sub_of_add_eq' h
  suffices ∃ x : D n, ∀ i, t.val * x.weights i = y.weights i.succ by
    obtain ⟨x,hx⟩ := this
    refine ⟨(t,x),?_⟩
    change join t x = y
    ext i
    cases i using Fin.cases with
    | zero => rw [first]; exact sub_sub_cancel _ _
    | succ i => rw [rest,hx]
  by_cases h : t.val = 0
  · refine ⟨.single 0,fun i => ?_⟩
    rw [h,zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => y.weights_nonneg j.succ)).mp
      (sum.trans h) i (Finset.mem_univ i)).symm
  · refine ⟨⟨Finsupp.equivFunOnFinite.symm (fun i => y.weights i.succ / t.val),?_,?_⟩,?_⟩
    · intro i
      simpa using div_nonneg (y.weights_nonneg i.succ) t.property.1
    · simp [Finsupp.sum_fintype, ← Finset.sum_div,sum,h]
    · intro i
      simp [mul_div_cancel₀ _ h]

theorem quot (n : ℕ) : IsQuotientMap (collapse n) := by
  let : T2Space (D (n+1)) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact (collapse n).continuous.isClosedMap.isQuotientMap (collapse n).continuous (onto n)

def face (i : Fin (n+2)) (x : D n) : D (n+1) := StdSimplex.map i.succAbove x

theorem gap (i : Fin (n+2)) (x : D n) : (face i x).weights i = 0 :=
  Finsupp.mapDomain_of_notMem_range x.weights i (by
    rintro ⟨j,h⟩; exact i.succAbove_ne j h)

theorem keep (i : Fin (n+2)) (x : D n) (j : Fin (n+1)) :
    (face i x).weights (i.succAbove j) = x.weights j :=
  Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := i)) _ _

theorem at_one (x : D n) : face 0 x = join 1 x := by
  ext i
  cases i using Fin.cases with
  | zero => simp [gap]
  | succ j => simpa using keep 0 x j

theorem side (i : Fin (n+2)) (t : I) (x : D n) :
    face i.succ (join t x) = join t (face i x) := by
  ext j
  cases j using Fin.succAboveCases i.succ with
  | x => rw [gap,rest,gap,mul_zero]
  | p j =>
    rw [keep]
    cases j using Fin.cases with
    | zero => rw [Fin.succ_succAbove_zero, first,first]
    | succ k => rw [Fin.succ_succAbove_succ, rest,rest,keep]

variable {Y : Type} [TopologicalSpace Y]
structure Retraction (Y : Type) [TopologicalSpace Y] where
  H : C(I × Y, Y)
  one : ∀ y, H (1,y) = y
  zero : ∀ n (s : C(D n, Y)) x y, H (0,s x) = H (0,s y)

namespace Retraction
variable (R : Retraction Y)
def along (s : C(D n,Y)) : C(I × D n,Y) :=
  R.H.comp ⟨fun p => (p.1,s p.2),continuous_fst.prodMk (s.continuous.comp continuous_snd)⟩

theorem fibers (s : C(D n,Y)) : Function.FactorsThrough (R.along s) (collapse n) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ (h : join t x = join u y)
  have a : t = u := by
    have e := congrArg (fun z => z.weights 0) h
    simp only [first] at e
    exact Subtype.ext (by linarith)
  subst u
  by_cases b : t.val = 0
  · have : t = 0 := Subtype.ext b
    subst t
    exact R.zero n s x y
  · have : x = y := by
      ext i
      exact mul_left_cancel₀ b (by simpa using congrArg (fun z => z.weights i.succ) h)
    rw [this]

def lift (s : C(D n,Y)) := (quot n).lift (R.along s) (R.fibers s)

theorem spec (s : C(D n,Y)) (t : I) (x : D n) :
    R.lift s (join t x) = R.H (t,s x) :=
  DFunLike.congr_fun ((quot n).lift_comp (R.along s) (R.fibers s)) (t,x)

def cones : Cones (TopCat.of Y) where
  cone _ s := TopCat.ofHom (R.lift s.hom)
  base n s := by
    ext x
    change R.lift s.hom (face 0 x) = s.hom x
    rw [at_one,spec,R.one]
  side n s i := by
    ext z
    obtain ⟨⟨t,x⟩,rfl⟩ := onto n z
    change R.lift s.hom (face i.succ (join t x)) =
      R.lift (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ s).hom (join t x)
    rw [side,spec,spec]
    rfl
end Retraction
end JSP1038.SimplexCone
