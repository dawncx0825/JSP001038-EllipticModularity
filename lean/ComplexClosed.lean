import ComplexQuadratic

/-! Direct divergence and curl identities in the two complex principal
series. No compact-quotient or Casimir assumptions. -/
noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent RamanujanSelberg
set_option maxHeartbeats 6000000

def velocity (i j : Fin 3) (g : GL (Fin 2) ℂ) :=
  phase g.val * num i j (g.val 1 0) (g.val 1 1) / radius g.val ^ 3

theorem radius_jet (i : Fin 3) (g : GL (Fin 2) ℂ) :
    HasDerivAt (fun t => radius (g * path i t).val) (dr i (g.val 1 0) (g.val 1 1)) 0 := by
  obtain ⟨a,b⟩ := row_jet i g
  have h := (a.mul a.star).add (b.mul b.star)
  simp only [path_zero,mul_one] at h
  simp only [radius_eq]
  exact h

theorem plus_jet (i j : Fin 3) (g : GL (Fin 2) ℂ) :
    HasDerivAt (fun t => plusForm (axis j) (g * path i t)) (velocity i j g) 0 := by
  obtain ⟨a,b⟩ := row_jet i g
  have h := q_jet j a.star b.star
  have n := radius_ne g.val g.det_ne_zero
  have n' : radius (g * path i 0).val ^ 2 ≠ 0 := by
    rw [path_zero,mul_one]
    exact pow_ne_zero 2 n
  have d := (h.const_mul (phase g.val)).div ((radius_jet i g).pow 2) n'
  have e (t : ℝ) : phase (g * path i t).val = phase g.val := by
    rw [phase,Units.val_mul,det_mul,path_det,mul_one]
    rfl
  simp only [plus_eq,e]
  refine d.congr_deriv ?_
  simp only [Pi.pow_apply,path_zero,mul_one,velocity,num]
  rw [← radius_eq]
  field_simp
  ring

theorem minus_jet (i j : Fin 3) (g : GL (Fin 2) ℂ) :
    HasDerivAt (fun t => minusForm (axis j) (g * path i t)) (-star (velocity i j g)) 0 := by
  simp only [minus_eq]
  exact (plus_jet i j g).star.neg

theorem velocity_symm (i j : Fin 3) : velocity i j = velocity j i := by
  funext g
  rw [velocity,num_symm]
  rfl

theorem velocity_trace (g : GL (Fin 2) ℂ) :
    velocity 0 0 g + velocity 1 1 g + velocity 2 2 g = 0 := by
  unfold velocity
  rw [← add_div,← add_div,← mul_add,← mul_add,num_trace,mul_zero,zero_div]

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.plus_jet
#print axioms JSP1038.Direct.ComplexVector.minus_jet
#print axioms JSP1038.Direct.ComplexVector.velocity_trace
