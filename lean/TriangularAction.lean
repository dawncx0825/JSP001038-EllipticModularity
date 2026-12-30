import TriangularGram
import TriangularOnto

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] (w : InfinitePlace K)

def adjust (e : Tag K) (x : Gi K) := x⁻¹ * sectionAt w e (position w x)

theorem scalar_adjust (e : Tag K) (x : Gi K) (v : InfinitePlace K) :
    (evalArch v (adjust w e x))ᴴ * evalArch v (adjust w e x) =
      (((size w x)⁻¹ : ℝ) : ℂ)^2 • (1 : Mat) := by
  have idv : evalArch v x⁻¹ * evalArch v x = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have nz := pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.mpr (size_pos w x).ne'))
  rw [adjust,map_mul,eval_section,Complex.ofReal_inv]
  have q : form (evalArch v x⁻¹ * matrix w e (position w x) v) = ((size w x : ℂ)⁻¹)^2 • (1 : Mat) := by
    rw [mul_form,matrix_form,Matrix.mul_smul,Matrix.smul_mul,← mul_form,idv,form,
      conjTranspose_one,mul_one]
  have f := Gram.swap (A := (evalArch v x⁻¹ * matrix w e (position w x) v)ᴴ) nz
  rw [conjTranspose_conjTranspose] at f
  simpa only [form,conjTranspose_conjTranspose] using f q

theorem position_mul (x b : Gi K) (r : ℝ) (hr : 0 < r)
    (hb : ∀ v, (evalArch v b)ᴴ * evalArch v b = (r : ℂ)^2 • (1 : Mat)) :
    position w (x*b) = position w x := by
  have a (v) := Gram.scale (evalArch v x) _ hr (hb v)
  have q : size w (x*b) = size w x * r := by rw [size,map_mul]; exact (a w).1
  have l (v) : len (evalArch v x * evalArch v b) = len (evalArch v x) * r := (a v).1
  have z (v) : off (evalArch v x * evalArch v b) = off (evalArch v x) * r := (a v).2.1
  have c (v) : height (evalArch v x * evalArch v b) = height (evalArch v x) * r := (a v).2.2
  simp only [position,q,map_mul,l,z,c,Complex.ofReal_mul,mul_div_mul_right _ _ hr.ne',
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem position_transport (g x : Gi K) (e : Tag K) :
    position w (g*x) = position w (g*sectionAt w e (position w x)) := by
  have h := position_mul w (g*x) (adjust w e x) _ (inv_pos.mpr (size_pos w x))
    (scalar_adjust w e x)
  rw [adjust,mul_assoc,mul_inv_cancel_left] at h
  exact h.symm

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.position_transport
