import TriangularComplex
import TriangularFibers

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

omit [NumberField K] in
theorem off_cont (v : InfinitePlace K) :
    Continuous (fun g : Gi K => off (evalArch v g)) := by
  have a := eval_cont v
  exact ((a.mul a.matrix_conjTranspose).matrix_elem 1 0).div
    (Complex.continuous_ofReal.comp (len_cont v))
    (fun g => Complex.ofReal_ne_zero.mpr (len_pos (Adelic.eval_det v g)).ne')

omit [NumberField K] in
theorem position_cont : Continuous (position w) := by
  have h : Continuous (size w) := len_cont w
  have h₀ (x) := (size_pos w x).ne'
  have o (v : InfinitePlace K) := (off_cont v).div (Complex.continuous_ofReal.comp h)
    (fun g => Complex.ofReal_ne_zero.mpr (h₀ g))
  unfold position
  refine Continuous.prodMk (continuous_pi fun v => ?_) (.prodMk (continuous_pi fun v => ?_)
    (.prodMk (continuous_pi fun v => ?_) (continuous_pi fun v => ?_)))
  · exact ((len_cont v.val).div h h₀).log (fun g =>
      div_ne_zero (len_pos (Adelic.eval_det v.val g)).ne' (h₀ g))
  · have b := (eval_cont v).matrix_det.norm.div (len_cont v)
      (fun g => (len_pos (Adelic.eval_det v g)).ne')
    exact (b.div h h₀).log (fun g =>
      div_ne_zero (height_pos (Adelic.eval_det v g)).ne' (h₀ g))
  · exact Complex.continuous_re.comp (o v)
  · exact Complex.continuous_im.comp (o v.val)

variable (U : Level K)
def posX : X U → Space w :=
  Quot.lift (fun x : G K => position w x.2) (by
    rintro x _ ⟨b,_,h,rfl⟩
    exact (same_pos w x.2 b.2 h).2.symm)

theorem posX_cont : Continuous (posX w U) :=
  continuous_quot_lift _ ((position_cont w).comp continuous_snd)

def radial (x : X U) := ‖toEuclidean (posX w U x)‖ ^ 2

theorem radial_cont : Continuous (radial w U) :=
  (toEuclidean.continuous.comp (posX_cont w U)).norm.pow 2

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.radial_cont
