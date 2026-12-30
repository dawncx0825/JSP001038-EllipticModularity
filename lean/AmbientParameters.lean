import AmbientProjection
import TriangularVelocity

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K)
def coordsLin : Parameters K →ₗ[ℝ] Space w where
  toFun := coordVector w
  map_add' a b := by
    ext v <;> simp [coordVector] <;> ring
  map_smul' c a := by
    ext v <;> simp [coordVector,Complex.real_smul] <;> ring

omit [NumberField K] in
theorem coordsLin_onto : Function.Surjective (coordsLin w) := by
  intro s
  let p : Parameters K := (fun v => firstLog w v s, s.2.1, lowerAt w s)
  have he (v : {v : InfinitePlace K // v ≠ w}) : p.1 v.val = s.1 v := by
    simp [p,firstLog,v.property]
  have hz : p.1 w = 0 := by simp [p,firstLog]
  refine ⟨p,?_⟩
  change coordVector w p = _
  ext v <;> simp only [coordVector,he,hz,sub_zero]
  · rfl
  · rfl
  · simp [p,lowerAt,v.property]

def spike (v : InfinitePlace K) (a b : ℝ) (z : ℂ) : Parameters K :=
  (Pi.single v a,Pi.single v b,Pi.single v z)

theorem params_sum (p : Parameters K) :
    ∑ v, spike v (p.1 v) (p.2.1 v) (p.2.2 v) = p := by
  ext v <;> simp [spike,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

omit [NumberField K] in
theorem local_combination (v : InfinitePlace K) (a b : ℝ) (z : ℂ) :
    spike v a b z =
      ((a+b)/2) • spike v 1 1 0 + ((a-b)/2) • spike v 1 (-1) 0 +
      (z.re/2) • spike v 0 0 2 + (-z.im/2) • spike v 0 0 (-2 * Complex.I) := by
  ext t <;> by_cases h : t = v <;>
    simp [spike,h,Complex.real_smul] <;> ring_nf
  exact (Complex.re_add_im z).symm

omit [NumberField K] in
theorem imag_zero (v : InfinitePlace K) (h : v.IsReal) :
    coordsLin w (spike v 0 0 (-2 * Complex.I)) = 0 := by
  change coordVector w _ = _
  have n (u : Cpl K) : u.val ≠ v := by
    intro e
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr u.property) (e.symm ▸ h)
  ext u <;> simp [coordVector,spike,Pi.single_apply,n]
  split <;> simp

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.coordsLin_onto
#print axioms JSP1038.Flat.Triangle.local_combination
