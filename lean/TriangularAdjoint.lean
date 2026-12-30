import TriangularDifferential

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

omit [NumberField K] in
theorem act_zero (g : Gi K) (hg : atInfinity g) : act w g 0 = 0 := by
  obtain ⟨r,p,h⟩ := hg
  have q := position_mul w 1 g r p (fun v => (h v).1)
  rw [one_mul,position_one] at q
  rw [← position_one,act_eval,mul_one,q,position_one]

theorem velocity_act (g : Gi K) (hg : atInfinity g) (v : InfinitePlace K) (s : Space w) :
    velocity w v (forward w g s) * evalArch v g = evalArch v g * velocity w v s := by
  let f := fun t : ℝ => t • s
  have hf : HasDerivAt f s 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const s
  have hz : f 0 = 0 := zero_smul _ _
  have ha : HasDerivAt (act w g ∘ f) (forward w g s) 0 := by
    rw [forward,position_one,push,← hz]
    exact ((act_smooth w g).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hf
  have hu : (act w g ∘ f) 0 = 0 := by rw [Function.comp_apply,hz,act_zero w g hg]
  ext i j
  have a := shape_jet w v ha hu
  have b := shape_jet w v hf hz
  have l : HasDerivAt (fun t => (shape w v (act w g (f t)) * evalArch v g) i j)
      ((velocity w v (forward w g s) * evalArch v g) i j) 0 := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((a i 0).mul_const _).add ((a i 1).mul_const _)
  have r : HasDerivAt (fun t => (evalArch v g * shape w v (f t)) i j)
      ((evalArch v g * velocity w v s) i j) 0 := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((b 0 j).const_mul _).add ((b 1 j).const_mul _)
  simp only [shape_act w v g hg] at l
  exact l.unique r

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.velocity_act
