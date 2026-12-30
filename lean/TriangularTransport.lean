import TriangularComplex
import TriangularFibers

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

def act (g : Gi K) (s : Space w) := position w (g * sectionAt w (tag 1) s)

omit [NumberField K] in
theorem act_eval (g x : Gi K) : act w g (position w x) = position w (g*x) :=
  (position_transport w g x (tag 1)).symm

omit [NumberField K] in
theorem act_one : act w 1 = id := by
  funext s
  rw [act,one_mul,pos_section]
  rfl

omit [NumberField K] in
theorem act_mul (g x : Gi K) : act w (g*x) = act w g ∘ act w x := by
  funext s
  change position w (g*x*sectionAt w (tag 1) s) =
    act w g (position w (x*sectionAt w (tag 1) s))
  rw [act_eval,mul_assoc]

theorem act_smooth (g : Gi K) : ContDiff ℝ ∞ (act w g) := position_smooth w g (tag 1)

def push (g : Gi K) (s : Space w) : Space w →L[ℝ] Space w := fderiv ℝ (act w g) s

omit [NumberField K] in
theorem push_one (s : Space w) : push w 1 s = ContinuousLinearMap.id ℝ _ := by
  rw [push,act_one,fderiv_id]

theorem push_mul (g x : Gi K) (s : Space w) :
    push w (g*x) s = (push w g (act w x s)).comp (push w x s) := by
  rw [push,act_mul]
  exact fderiv_comp _ ((act_smooth w g).differentiable (by simp) _)
    ((act_smooth w x).differentiable (by simp) _)

def forward (g : Gi K) := push w g (position w 1)
def inverse (g : Gi K) := push w g⁻¹ (position w g)

theorem forward_inverse (g : Gi K) :
    (forward w g).comp (inverse w g) = ContinuousLinearMap.id ℝ _ := by
  have h := push_mul w g g⁻¹ (position w g)
  rw [mul_inv_cancel,push_one,act_eval,inv_mul_cancel] at h
  exact h.symm

theorem inverse_forward (g : Gi K) :
    (inverse w g).comp (forward w g) = ContinuousLinearMap.id ℝ _ := by
  have h := push_mul w g⁻¹ g (position w 1)
  rw [inv_mul_cancel,push_one,act_eval,mul_one] at h
  exact h.symm

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.push_mul
#print axioms JSP1038.Flat.Triangle.forward_inverse
#print axioms JSP1038.Flat.Triangle.inverse_forward
