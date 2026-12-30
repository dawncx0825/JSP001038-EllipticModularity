import CentralFlow

/-! Exponentials in the off-diagonal tangent directions over both ℝ and ℂ. -/
noncomputable section
namespace JSP1038.Direct
open Matrix
set_option maxHeartbeats 5000000
variable {𝕜 : Type} [RCLike 𝕜]

def cross (u v : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 := !![0,u;v,0]
def splitH (𝕜 : Type) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 := !![1,0;0,-1]
def mid (t : ℝ) := (Real.exp t + Real.exp (-t))/2
def gap (t : ℝ) := (Real.exp t - Real.exp (-t))/2
def hyper (u v : 𝕜) (t : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![(mid t : 𝕜), u * (gap t : 𝕜); v * (gap t : 𝕜), (mid t : 𝕜)]
def splitExp (𝕜 : Type) [RCLike 𝕜] (t : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.diagonal ![(Real.exp t : 𝕜),(Real.exp (-t) : 𝕜)]

theorem exp_split (h : ExpLaw 𝕜) (t : ℝ) :
    NormedSpace.exp ((t : 𝕜) • splitH 𝕜) = splitExp 𝕜 t := by
  have e : (t : 𝕜) • splitH 𝕜 = Matrix.diagonal ![(t : 𝕜),((-t : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [splitH]
  rw [e,Matrix.exp_diagonal,splitExp]
  congr 1
  funext i
  rw [Pi.coe_exp]
  fin_cases i
  · exact h t
  · exact h (-t)

theorem exp_cross (h : ExpLaw 𝕜) {u v : 𝕜} (p : u*v = 1) (t : ℝ) :
    NormedSpace.exp ((t : 𝕜) • cross u v) = hyper u v t := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![1,1;v,-v]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := !![1/2,u/2;1/2,-u/2]
  have m : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination p
  have n : A⁻¹ = B := Matrix.inv_eq_right_inv m
  have k : IsUnit A := ⟨⟨A,B,m,mul_eq_one_comm.mp m⟩,rfl⟩
  have e : cross u v = A * splitH 𝕜 * A⁻¹ := by
    rw [n]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,splitH,cross,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [e,← Matrix.smul_mul,← Matrix.mul_smul,Matrix.exp_conj _ _ k,exp_split h,n]
  ext i j
  have m1 : (mid t : 𝕜) = ((Real.exp t : 𝕜) + (Real.exp (-t) : 𝕜)) / 2 := by
    change algebraMap ℝ 𝕜 ((Real.exp t + Real.exp (-t)) / 2) = _
    rw [map_div₀,map_add,map_ofNat]
  have m2 : (gap t : 𝕜) = ((Real.exp t : 𝕜) - (Real.exp (-t) : 𝕜)) / 2 := by
    change algebraMap ℝ 𝕜 ((Real.exp t - Real.exp (-t)) / 2) = _
    rw [map_div₀,map_sub,map_ofNat]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,splitExp,hyper,m1,m2]
  fin_cases i <;> fin_cases j <;>
    norm_num [A,B,Matrix.diagonal_apply] <;>
    first | ring1 | linear_combination ((Real.exp t : 𝕜) / 2 + (Real.exp (-t) : 𝕜) / 2) * p

end JSP1038.Direct
#print axioms JSP1038.Direct.exp_split
#print axioms JSP1038.Direct.exp_cross
