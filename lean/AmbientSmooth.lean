import AmbientGram

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

variable (w : InfinitePlace K) (x : Gi K)

theorem coords_smooth : ContDiffAt ℝ ∞ (gramCoords w) (gramMap (raw x)) := by
  let m := gramMap (raw x)
  have e (v : InfinitePlace K) (i j : Fin 2) :
      ContDiffAt ℝ ∞ (fun a : Ambient K => a v i j) m := (entry v i j).contDiff.contDiffAt
  have l (v : InfinitePlace K) : radius (m v) ≠ 0 := (len_pos (eval_det v x)).ne'
  have a (v : InfinitePlace K) : ContDiffAt ℝ ∞ (fun y : Ambient K => radius (y v)) m :=
    (Complex.reCLM.contDiff.contDiffAt.comp m (e v 0 0)).sqrt
      (Real.sqrt_pos.mp (len_pos (eval_det v x))).ne'
  have d (v : InfinitePlace K) : ContDiffAt ℝ ∞ (fun y : Ambient K => (y v).det) m := by
    simp only [det_fin_two]
    exact ((e v 0 0).mul (e v 1 1)).sub ((e v 0 1).mul (e v 1 0))
  have t (v : InfinitePlace K) : (m v).det.re ≠ 0 := by
    change (form (evalArch v x)).det.re ≠ 0
    rw [form_det,← Complex.ofReal_pow,Complex.ofReal_re]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (eval_det v x))
  have b (v : InfinitePlace K) : ContDiffAt ℝ ∞ (fun y : Ambient K => altitude (y v)) m :=
    ((Complex.reCLM.contDiff.contDiffAt.comp m (d v)).sqrt (t v)).div (a v) (l v)
  have q (v : InfinitePlace K) : altitude (m v) ≠ 0 := by
    change altitude (form (evalArch v x)) ≠ 0
    rw [altitude_form]
    exact (height_pos (eval_det v x)).ne'
  have z (v : InfinitePlace K) : ContDiffAt ℝ ∞
      (fun y : Ambient K => offset (y v) / radius (y w)) m := by
    simp only [offset,div_eq_mul_inv,← Complex.ofReal_inv]
    exact ((e v 1 0).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp m ((a v).inv (l v)))).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp m ((a w).inv (l w)))
  unfold gramCoords
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun v => ?_)
    (.prodMk (contDiffAt_pi.mpr fun v => ?_)
      (.prodMk (contDiffAt_pi.mpr fun v => ?_) (contDiffAt_pi.mpr fun v => ?_)))
  · exact ((a v.val).div (a w) (l w)).log (div_ne_zero (l v.val) (l w))
  · exact ((b v).div (a w) (l w)).log (div_ne_zero (q v) (l w))
  · exact Complex.reCLM.contDiff.contDiffAt.comp m (z v)
  · exact Complex.imCLM.contDiff.contDiffAt.comp m (z v.val)

theorem ambient_smooth : ContDiffAt ℝ ∞ (ambientPos w) (raw x) :=
  (coords_smooth w x).comp _ gramMap_smooth.contDiffAt

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.ambient_smooth
