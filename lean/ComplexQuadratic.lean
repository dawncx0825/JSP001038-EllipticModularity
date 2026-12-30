import ComplexJet

noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent
set_option maxHeartbeats 5100000

def q (j : Fin 3) (x y : ℂ) := (y * axis j 0 0 - x * axis j 1 0) * x +
    (y * axis j 0 1 - x * axis j 1 1) * y

def dq (j : Fin 3) (x y dx dy : ℂ) :=
  (dy * axis j 0 0 - dx * axis j 1 0) * x + (y * axis j 0 0 - x * axis j 1 0) * dx +
  ((dy * axis j 0 1 - dx * axis j 1 1) * y + (y * axis j 0 1 - x * axis j 1 1) * dy)

theorem q_jet {a b : ℝ → ℂ} {x y : ℂ} (j : Fin 3) (h : HasDerivAt a x 0)
    (k : HasDerivAt b y 0) :
    HasDerivAt (fun t => q j (a t) (b t)) (dq j (a 0) (b 0) x y) 0 :=
  (((k.mul_const (axis j 0 0)).sub (h.mul_const (axis j 1 0))).mul h).add
    (((k.mul_const (axis j 0 1)).sub (h.mul_const (axis j 1 1))).mul k)

theorem plus_eq (j : Fin 3) (g : GL (Fin 2) ℂ) :
    plusForm (axis j) g =
      phase g.val * q j (star (g.val 1 0)) (star (g.val 1 1)) / radius g.val ^ 2 := by
  simp only [plusForm,q,Matrix.mul_apply,Fin.sum_univ_two]
  simp [adjugate_fin_two,star_eq_conjTranspose]
  ring

theorem minus_eq (j : Fin 3) (g : GL (Fin 2) ℂ) :
    minusForm (axis j) g = -star (plusForm (axis j) g) := by
  have s : star (radius g.val) = radius g.val := by
    simp [radius_eq,mul_comm]
  rw [plus_eq,star_div₀,star_pow,s,star_mul]
  fin_cases j <;>
    simp [q,minusForm,axis,splitH,cross,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring

def dr (i : Fin 3) (a b : ℂ) :=
  da i a b * star a + a * star (da i a b) + (db i a b * star b + b * star (db i a b))

def num (i j : Fin 3) (a b : ℂ) :=
  dq j (star a) (star b) (star (da i a b)) (star (db i a b)) * (a*star a+b*star b)
    - 2 * q j (star a) (star b) * dr i a b

theorem num_symm (i j : Fin 3) (a b : ℂ) : num i j a b = num j i a b := by
  fin_cases i <;> fin_cases j <;>
    simp [num,dq,q,dr,axis,splitH,cross,da,db] <;> ring

theorem num_trace (a b : ℂ) : num 0 0 a b + num 1 1 a b + num 2 2 a b = 0 := by
  simp [num,dq,q,dr,axis,splitH,cross,da,db]
  ring_nf
  simp [Complex.I_sq]

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.minus_eq
#print axioms JSP1038.Direct.ComplexVector.num_symm
#print axioms JSP1038.Direct.ComplexVector.num_trace
