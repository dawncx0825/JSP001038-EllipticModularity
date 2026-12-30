import RealLowest

/-! Both tangent directions of the real lowest compact type. -/
noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix Tangent JSP1038.Compact AutomorphicRepresentation
set_option maxHeartbeats 5000000

def character (i : Bool) : (Bool → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj false + signI i • LinearMap.proj true

theorem rotation_factor (i : Bool) (v : Bool → ℂ) (k : SO) :
    character i (symmetric k v) = z i k.val ^ 2 * character i v := by
  have e : z i k.val = rotation k 1 1 + signI i * rotation k 1 0 := rfl
  change Tangent.row (rotation k * plane v * rotation k⁻¹) false +
    signI i * Tangent.row (rotation k * plane v * rotation k⁻¹) true =
    z i k.val ^ 2 * (v false + signI i * v true)
  rw [rotation_inv,e]
  cases i <;> simp [Tangent.row,plane,Matrix.mul_apply,Fin.sum_univ_two,
    (rotation_rows k).1,(rotation_rows k).2,signI] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def direction (e : ℕ) (f : maps symmetric) : (Bool → ℂ) →ₗ[ℂ] Functions ℝ :=
  (character false).smulRight (Ladder.mode Complex.I f • wave e false 0) +
  (character true).smulRight (Ladder.mode (-Complex.I) f • wave e true 0)

theorem direction_test (e : ℕ) (f : maps symmetric) :
    direction e f (Pi.single false 1) = lift e f := by
  simp [direction,character,lift]

theorem direction_mem {e : Fin 2 → ℕ} (h : e 0 % 2 = e 1 % 2)
    (f : maps symmetric) (v : Bool → ℂ) :
    direction (e 0) f v ∈ Series.moduleR e := by
  apply (Series.moduleR e).add_mem
  · exact (Series.moduleR e).smul_mem _ ((Series.moduleR e).smul_mem _ (in_block h false 0))
  · exact (Series.moduleR e).smul_mem _ ((Series.moduleR e).smul_mem _ (in_block h true 0))

theorem direction_right (e : ℕ) (f : maps symmetric) (v : Bool → ℂ) (k : SO) :
    rt (asGL k) (direction e f v) = direction e f (symmetric k v) := by
  obtain ⟨u,h⟩ := mem_specialUnitaryGroup_iff.mp k.property
  have a (g : GL (Fin 2) ℝ) (i : Bool) :
      wave e i 0 (g * asGL k) = z i k.val ^ 2 * wave e i 0 g := by
    change term e i 0 (g.val * k.val) = _
    rw [right _ u,h]
    simp [delta,wave]
  funext g
  simp only [rt,direction,LinearMap.add_apply,LinearMap.smulRight_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,a,rotation_factor]
  ring

def readAt (e : ℕ) (v : Bool → ℂ) : maps symmetric →ₗ[ℂ] Functions ℝ where
  toFun f := direction e f v
  map_add' f g := by
    simp only [direction,LinearMap.add_apply,LinearMap.smulRight_apply,map_add,add_smul,smul_add]
    abel
  map_smul' c f := by
    simp only [direction,LinearMap.add_apply,LinearMap.smulRight_apply,map_smul,
      RingHom.id_apply,smul_add,smul_eq_mul,mul_smul]
    rw [smul_comm (character false v) c,smul_comm (character true v) c]

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.direction_test
#print axioms JSP1038.Direct.RealVector.direction_mem
#print axioms JSP1038.Direct.RealVector.direction_right
