import FlatForms
import JSP1038.ArchPath

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] (w : InfinitePlace K)

abbrev Cpl (K : Type) [Field K] := {v : InfinitePlace K // v.IsComplex}
abbrev Space := ({v : InfinitePlace K // v ≠ w} → ℝ) × (InfinitePlace K → ℝ) ×
  (InfinitePlace K → ℝ) × (Cpl K → ℝ)

def domain [NumberField K] : Domain (Space w) where
  U := Set.univ
  op := isOpen_univ
  origin := Set.mem_univ _
  radial _ _ _ _ := Set.mem_univ _

def phase (g : Gi K) := fun v : InfinitePlace K => orient v g

theorem phase_mul (g b : Gi K) : phase (g*b) = phase g * phase b := by
  funext v
  by_cases h : v.IsReal
  · simp only [phase,Pi.mul_apply,orient_real _ h,map_mul,det_mul,norm_mul,Complex.ofReal_mul]
    ring
  · simp [phase,orient,h]

abbrev Tag (K : Type) [Field K] := Set.range (phase (K := K))
def tag (g : Gi K) : Tag K := ⟨phase g,g,rfl⟩
def perm [NumberField K] (γ : RationalGroup K) (e : Tag K) : Tag K :=
  ⟨phase ((JSP1038.diagonal γ⁻¹).2) * e.val,by
    obtain ⟨g,h⟩ := e.property
    exact ⟨_,(phase_mul (JSP1038.diagonal γ⁻¹).2 g).trans (by rw [h])⟩⟩

theorem perm_eval [NumberField K] (γ : RationalGroup K) (x : Gi K) :
    tag ((JSP1038.diagonal γ⁻¹).2 * x) = perm γ (tag x) :=
  Subtype.ext (phase_mul _ x)

def position (g : Gi K) : Space w :=
  (fun v => Real.log (len (evalArch v.val g) / size w g),
   fun v => Real.log (height (evalArch v g) / size w g),
   fun v => (off (evalArch v g) / size w g).re,
   fun v => (off (evalArch v.val g) / size w g).im)

def lengthAt (s : Space w) (v : InfinitePlace K) : ℝ :=
  if h : v = w then 1 else Real.exp (s.1 ⟨v,h⟩)
def lowerAt (s : Space w) (v : InfinitePlace K) : ℂ :=
  ⟨s.2.2.1 v, if h : v.IsComplex then s.2.2.2 ⟨v,h⟩ else 0⟩

def matrix (e : Tag K) (s : Space w) (v : InfinitePlace K) : Mat :=
  tri (lengthAt w s v) (lowerAt w s v) (Real.exp (s.2.1 v)) (e.val v)

theorem length_pos (s : Space w) (v : InfinitePlace K) : 0 < lengthAt w s v := by
  unfold lengthAt; split <;> positivity

theorem phase_norm (e : Tag K) (v : InfinitePlace K) : ‖e.val v‖ = 1 := by
  obtain ⟨g,h⟩ := e.property
  rw [← h]
  exact orient_norm v g

theorem matrix_det (e : Tag K) (s : Space w) (v : InfinitePlace K) :
    (matrix w e s v).det ≠ 0 := by
  rw [matrix,tri_det]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (length_pos w s v).ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)))

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.phase_mul
#print axioms JSP1038.Flat.Triangle.matrix_det
