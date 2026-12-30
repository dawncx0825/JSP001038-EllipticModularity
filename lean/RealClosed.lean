import RealJet
import RealDirections

/-! In the orthogonal H,S frame the two first derivatives are symmetric
in the differentiation and form slots, and the trace is zero. -/
noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix RamanujanSelberg Tangent JSP1038.Compact
set_option maxHeartbeats 4700000
def axis (i : Bool) : R := if i then exchange else splitH ℝ
def coeff (i j : Bool) : ℂ := if j then signI i else 1

theorem jet_axis (e : ℕ) (i j : Bool) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t => wave e i 0 (g * path (axis j) t))
      (coeff i j * (2 * wave e i 1 g)) 0 := by
  cases j
  · simpa only [coeff,axis,Bool.false_eq_true,ite_false,one_mul] using jet_H e i g
  · exact jet_S e i g

def value (e : ℕ) (x : maps symmetric) (i j : Bool) (g : GL (Fin 2) ℝ) : ℂ :=
  coeff false j * (Ladder.mode Complex.I x * (coeff false i * (2 * wave e false 1 g))) +
  coeff true j * (Ladder.mode (-Complex.I) x * (coeff true i * (2 * wave e true 1 g)))

theorem read_coeff (i j : Bool) : character i (Pi.single j 1) = coeff i j := by
  cases j <;> simp [character,coeff]

theorem jet_direction (e : ℕ) (x : maps symmetric) (i j : Bool) :
    lie (.id _) (axis i) (direction e x (Pi.single j 1)) = value e x i j := by
  funext g
  let a := Ladder.mode Complex.I x
  let b := Ladder.mode (-Complex.I) x
  have q := (((jet_axis e false i g).const_mul a).const_mul (coeff false j)).add
    (((jet_axis e true i g).const_mul b).const_mul (coeff true j))
  change deriv (fun t => direction e x (Pi.single j 1) (g * path (axis i) t)) 0 = _
  simp only [direction,LinearMap.add_apply,LinearMap.smulRight_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,read_coeff]
  exact q.deriv

theorem closed (e : ℕ) (x : maps symmetric) (i j : Bool) :
    lie (.id _) (axis i) (direction e x (Pi.single j 1)) =
      lie (.id _) (axis j) (direction e x (Pi.single i 1)) := by
  rw [jet_direction,jet_direction]
  funext g
  unfold value
  ring

theorem coclosed (e : ℕ) (x : maps symmetric) :
    lie (.id _) (axis false) (direction e x (Pi.single false 1)) +
      lie (.id _) (axis true) (direction e x (Pi.single true 1)) = 0 := by
  rw [jet_direction,jet_direction]
  funext g
  simp [value,coeff,signI]
  ring_nf
  simp [Complex.I_sq]

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.closed
#print axioms JSP1038.Direct.RealVector.coclosed
