import TriangularTransport

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RegularFamily (f : E → Gi K) : Prop :=
  ∀ (v : InfinitePlace K) (i j : Fin 2), ContDiff ℝ ∞ (fun s => evalArch v (f s) i j)

omit [NumberField K] in
theorem RegularFamily.mul {f g : E → Gi K} (h : RegularFamily f) (k : RegularFamily g) :
    RegularFamily (fun s => f s * g s) := by
  intro v i j
  simp only [map_mul,Matrix.mul_apply]
  exact .sum fun a _ => (h v i a).mul (k v a j)

omit [NumberField K] in
theorem RegularFamily.det {f : E → Gi K} (h : RegularFamily f) (v : InfinitePlace K) :
    ContDiff ℝ ∞ (fun s => (evalArch v (f s)).det) := by
  simp only [det_fin_two]
  exact ((h v 0 0).mul (h v 1 1)).sub ((h v 0 1).mul (h v 1 0))

theorem position_family {f : E → Gi K} (h : RegularFamily f) :
    ContDiff ℝ ∞ (fun s => position w (f s)) := by
  have a (v : InfinitePlace K) (i j : Fin 2) :
      ContDiff ℝ ∞ (fun s => form (evalArch v (f s)) i j) := by
    simp only [form,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
    exact .sum fun k _ => (h v i k).mul (Complex.conjCLE.contDiff.comp (h v j k))
  have b (v : InfinitePlace K) : ContDiff ℝ ∞ (fun s => len (evalArch v (f s))) :=
    (Complex.reCLM.contDiff.comp (a v 0 0)).sqrt fun s =>
      (Real.sqrt_pos.mp (len_pos (eval_det v (f s)))).ne'
  have p (v : InfinitePlace K) (s : E) : len (evalArch v (f s)) ≠ 0 :=
    (len_pos (eval_det v (f s))).ne'
  have c (v : InfinitePlace K) : ContDiff ℝ ∞ (fun s => height (evalArch v (f s))) :=
    ((h.det v).norm ℝ (fun s => eval_det v (f s))).div (b v) (p v)
  have z (v : InfinitePlace K) : ContDiff ℝ ∞ (fun s => off (evalArch v (f s)) /
      (len (evalArch w (f s)) : ℂ)) := by
    simp only [off,div_eq_mul_inv,← Complex.ofReal_inv]
    exact ((a v 1 0).mul (Complex.ofRealCLM.contDiff.comp ((b v).inv (p v)))).mul
      (Complex.ofRealCLM.contDiff.comp ((b w).inv (p w)))
  unfold position
  refine ContDiff.prodMk (contDiff_pi.mpr fun v => ?_)
    (.prodMk (contDiff_pi.mpr fun v => ?_)
      (.prodMk (contDiff_pi.mpr fun v => ?_) (contDiff_pi.mpr fun v => ?_)))
  · exact ((b v.val).div (b w) (p w)).log (fun s => div_ne_zero (p _ s) (p w s))
  · exact ((c v).div (b w) (p w)).log
      (fun s => div_ne_zero (height_pos (eval_det v (f s))).ne' (p w s))
  · exact Complex.reCLM.contDiff.comp (z v)
  · exact Complex.imCLM.contDiff.comp (z v.val)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.RegularFamily.mul
#print axioms JSP1038.Flat.Triangle.position_family
