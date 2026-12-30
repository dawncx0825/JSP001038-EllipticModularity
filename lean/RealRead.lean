import RealLadder

noncomputable section
namespace JSP1038.Direct
open Matrix Tangent JSP1038.Compact
set_option maxHeartbeats 3800000

theorem rotation_rows (g : SO) :
    rotation g 1 0 = -rotation g 0 1 ∧ rotation g 1 1 = rotation g 0 0 := by
  have e : rotation g * (rotation g)ᵀ = 1 := by
    rw [← rotation_inv,← map_mul,mul_inv_cancel,map_one]
  have h := congrArg (fun m : Mat => m 0 0) e
  have k := congrArg (fun m : Mat => m 0 1) e
  simp only [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply,one_apply,
    ↓reduceIte,Fin.zero_ne_one] at h k
  have d : rotation g 0 0 * rotation g 1 1 - rotation g 0 1 * rotation g 1 0 = 1 := by
    have he := g.property
    rw [mem_specialUnitaryGroup_iff,det_fin_two] at he
    change (g.val 0 0 : ℂ) * (g.val 1 1 : ℂ) - (g.val 0 1 : ℂ) * (g.val 1 0 : ℂ) = 1
    exact_mod_cast he.2
  constructor
  · linear_combination rotation g 0 0 * k - rotation g 0 1 * d - rotation g 1 0 * h
  · linear_combination rotation g 0 1 * k + rotation g 0 0 * d - rotation g 1 1 * h

theorem first_mode (g : SO) :
    symmetric g (Pi.single false 1) =
      ((rotation g 0 0)^2 - (rotation g 0 1)^2) • (Pi.single false 1 : Bool → ℂ) +
      (-2 * rotation g 0 0 * rotation g 0 1) • (Pi.single true 1 : Bool → ℂ) := by
  change Tangent.row (rotation g * plane (Pi.single false 1) * rotation g⁻¹) = _
  rw [rotation_inv]
  funext i
  cases i <;> simp [Tangent.row,plane,Matrix.mul_apply,Fin.sum_univ_two,
    (rotation_rows g).1,(rotation_rows g).2] <;> ring

theorem real_read (f : maps symmetric) (g : SO) :
    Probe.realEval f g =
      Ladder.mode Complex.I f * (rotation g 0 0 + Complex.I * rotation g 0 1)^2 +
      Ladder.mode (-Complex.I) f * (rotation g 0 0 - Complex.I * rotation g 0 1)^2 := by
  change f.val g (Pi.single false 1) = _
  rw [at_one,first_mode,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have m (s : ℂ) : Ladder.mode s f =
      (f.val 1 (Pi.single false 1) + s * f.val 1 (Pi.single true 1))/2 := by
    change ((twoLines symmetric f) false + s * (twoLines symmetric f) true) / 2 = _
    simp only [twoLines,LinearEquiv.trans_apply,Module.Basis.constr_symm_apply,Pi.basisFun_apply]
    rfl
  rw [m,m]
  let x := f.val 1 (Pi.single false 1)
  let y := f.val 1 (Pi.single true 1)
  let a := rotation g 0 0
  let b := rotation g 0 1
  change (a^2-b^2)*x + (-2*a*b)*y =
    ((x+Complex.I*y)/2)*(a+Complex.I*b)^2 + ((x+ -Complex.I*y)/2)*(a-Complex.I*b)^2
  linear_combination (-b^2*x - 2*a*b*y) * Complex.I_sq

end JSP1038.Direct
#print axioms JSP1038.Direct.real_read
