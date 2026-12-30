import TriangularReading

section EvaluationLaws
namespace JSP1038.Flat.Triangle
open NumberField
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (n : ℕ)

theorem read_sum (a b : Family w n) :
    readAt w n (a+b) = readAt w n a + readAt w n b := rfl

theorem read_scale (c : ℂ) (a : Family w n) :
    readAt w n (c • a) = c • readAt w n a := rfl

theorem read_nil : readAt w n 0 = 0 := rfl

theorem star_product {X : Type} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => star (f x) * g x) :=
  hf.star.mul hg

theorem complex_sum {X : Type} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x + g x) :=
  hf.add hg

end JSP1038.Flat.Triangle
end EvaluationLaws
#print axioms JSP1038.Flat.Triangle.read_sum
#print axioms JSP1038.Flat.Triangle.read_scale
#print axioms JSP1038.Flat.Triangle.read_nil
#print axioms JSP1038.Flat.Triangle.star_product
#print axioms JSP1038.Flat.Triangle.complex_sum
