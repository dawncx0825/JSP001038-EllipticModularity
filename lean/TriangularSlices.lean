import TriangularGluing
import SliceAverage

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

open Adelic.Sections Adelic.Sections.ArchComplex
variable {U : Level K} (W : Cutoff U) {n : ℕ}

def RegularCut : Prop :=
  ∀ (y : Gf K) (e : Tag K), ContDiff ℝ ∞
    (fun s => W.w (Adelic.mk U (y,sectionAt w e s)))

theorem cutoff_rep (y : Gf K) (x : Gi K) :
    W.w (Adelic.mk U (y,sectionAt w (tag x) (position w x))) = W.w (Adelic.mk U (y,x)) := by
  symm
  apply congrArg W.w
  apply (mk_eq_iff U _ _).mpr
  exact ⟨by change y⁻¹ * y ∈ U.val; simp,section_rep w x⟩

def scaled (h : RegularCut w W) (y : Gf K) (a : Family w n) : Family w n :=
  fun e => ⟨fun s => W.w (Adelic.mk U (y,sectionAt w e s)) • (a e).val s,
    fun s hs => (h y e).contDiffAt.smul ((a e).property.1 s hs),
    fun _ k => (k (Set.mem_univ _)).elim⟩

theorem read_scaled (h : RegularCut w W) (y : Gf K) (a : Family w n) (x : Gi K) :
    readAt w n (scaled w W h y a) x = W.w (Adelic.mk U (y,x)) • readAt w n a x := by
  change (W.w (Adelic.mk U (y,sectionAt w (tag x) (position w x))) •
    (a (tag x)).val (position w x)).compContinuousLinearMap (forward w x) = _
  rw [cutoff_rep]
  rfl

def chart (h : RegularCut w W) (n : ℕ) : SliceChart (archComplex w) U n W where
  B := Coeff (Space w) n
  read := readAt w n
  faithful := faithful w n
  pull := pull w
  glue := glue w
  scale y a := ⟨_,read_scaled w W h y a⟩

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.chart
