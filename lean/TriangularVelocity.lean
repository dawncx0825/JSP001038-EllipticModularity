import TriangularShape

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

def firstLog (v : InfinitePlace K) : Space w →ₗ[ℝ] ℝ where
  toFun s := if h : v = w then 0 else s.1 ⟨v,h⟩
  map_add' a b := by split <;> simp
  map_smul' a b := by split <;> simp

def secondLog (v : InfinitePlace K) : Space w →ₗ[ℝ] ℝ where
  toFun s := s.2.1 v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lowerMap (v : InfinitePlace K) : Space w →ₗ[ℝ] ℂ where
  toFun s := lowerAt w s v
  map_add' a b := by
    apply Complex.ext <;> by_cases h : v.IsComplex <;> simp [lowerAt,h]
  map_smul' a b := by
    apply Complex.ext <;> by_cases h : v.IsComplex <;> simp [lowerAt,h]

theorem line_jet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Space w →ₗ[ℝ] V) {f : ℝ → Space w} {s : Space w} (hf : HasDerivAt f s 0) :
    HasDerivAt (fun t => L (f t)) (L s) 0 :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf

theorem first_jet (v : InfinitePlace K) {f : ℝ → Space w} {s : Space w}
    (hf : HasDerivAt f s 0) (h : f 0 = 0) :
    HasDerivAt (fun t => (lengthAt w (f t) v : ℂ)) (firstLog w v s : ℂ) 0 := by
  have e : ∀ a, lengthAt w a v = Real.exp (firstLog w v a) := by
    intro a
    simp only [lengthAt,firstLog,LinearMap.coe_mk,AddHom.coe_mk]
    split <;> simp
  simp only [e]
  simpa only [h,map_zero,Real.exp_zero,one_mul] using
    (line_jet w (firstLog w v) hf).exp.ofReal_comp

theorem second_jet (v : InfinitePlace K) {f : ℝ → Space w} {s : Space w}
    (hf : HasDerivAt f s 0) (h : f 0 = 0) :
    HasDerivAt (fun t => (Real.exp (secondLog w v (f t)) : ℂ)) (secondLog w v s : ℂ) 0 := by
  simpa only [h,map_zero,Real.exp_zero,one_mul] using
    (line_jet w (secondLog w v) hf).exp.ofReal_comp

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.first_jet
#print axioms JSP1038.Flat.Triangle.second_jet
