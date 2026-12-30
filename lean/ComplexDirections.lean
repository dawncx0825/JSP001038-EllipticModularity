import ComplexRead

/-! A matrix model of the full three-dimensional compact type, in both
orders of the inducing characters. -/
noncomputable section
namespace JSP1038.Direct.ComplexVector
open Tangent Matrix AutomorphicRepresentation
set_option maxHeartbeats 5700000

def plusForm (X : Mat) (g : GL (Fin 2) ℂ) :=
  phase g.val * (adjugate (star g.val) * X * star g.val) 0 1 / radius g.val ^ 2

def minusForm (X : Mat) (g : GL (Fin 2) ℂ) :=
  -star (phase g.val) * (g.val * X * adjugate g.val) 1 0 / radius g.val ^ 2

def top : Mat := !![0,1;0,0]

theorem first : plusForm top = vector (.id ℂ) 1 := by
  funext g
  simp [plusForm,top,vector,poly,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,star_eq_conjTranspose]

theorem second : minusForm top = vector (starRingEnd ℂ) 0 := by
  funext g
  simp [minusForm,top,vector,poly,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    radius_eq]
  ring

theorem det_weight (k : Mat) (h : k ∈ unitaryGroup (Fin 2) ℂ) :
    phase k * star k.det = 1 ∧ star (phase k) * k.det = 1 := by
  have d : k.det * star k.det = 1 := (det_of_mem_unitary h).2
  have t := congrArg norm d
  rw [norm_mul,norm_star,norm_one] at t
  have e : ‖k.det‖ = 1 := by nlinarith [norm_nonneg k.det]
  simpa [phase,e,mul_comm] using And.intro d ((mul_comm _ _).trans d)

theorem adj_unit (k : Mat) (h : k ∈ unitaryGroup (Fin 2) ℂ) :
    adjugate k = k.det • star k := by
  calc
    adjugate k = adjugate k * (k * star k) := by rw [mem_unitaryGroup_iff.mp h,mul_one]
    _ = _ := by rw [← mul_assoc,adjugate_mul,smul_mul_assoc,one_mul]

theorem plus_right (X : Mat) (k : UnitaryMatrices 2 ℂ) :
    rt k.val (plusForm X) = plusForm (k.val.val * X * star k.val.val) := by
  funext g
  have a : adjugate (star k.val.val) = star k.val.val.det • k.val.val := by
    have h : star k.val.val ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_star]
      exact mem_unitaryGroup_iff'.mp k.property
    rw [adj_unit _ h,star_star,star_eq_conjTranspose,det_conjTranspose]
  simp only [rt,plusForm,Units.val_mul,phase_mul,radius_right _ _ k.property,
    star_mul,adjugate_mul_distrib,a,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,mul_assoc]
  rw [← mul_assoc (phase k.val.val),(det_weight _ k.property).1,one_mul]

theorem minus_right (X : Mat) (k : UnitaryMatrices 2 ℂ) :
    rt k.val (minusForm X) = minusForm (k.val.val * X * star k.val.val) := by
  funext g
  simp only [rt,minusForm,Units.val_mul,phase_mul,radius_right _ _ k.property,
    star_mul,adjugate_mul_distrib,adj_unit _ k.property,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have h := (det_weight _ k.property).2
  rw [mul_comm (star (phase k.val.val)),neg_mul,neg_mul,mul_assoc,← mul_assoc (star (phase k.val.val)),h,one_mul]

def plusMap : Mat →ₗ[ℂ] Functions ℂ where
  toFun := plusForm
  map_add' X Y := by funext g; simp [plusForm,mul_add,add_mul,add_div]
  map_smul' c X := by funext g; simp [plusForm]; ring

def minusMap : Mat →ₗ[ℂ] Functions ℂ where
  toFun := minusForm
  map_add' X Y := by funext g; simp [minusForm,mul_add,add_mul,add_div]
  map_smul' c X := by funext g; simp [minusForm]; ring

def tilt : SU :=
  ⟨!![3/5,-4/5;4/5,3/5],by
    rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff,det_fin_two]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,star_eq_conjTranspose,map_ofNat]
    · norm_num⟩

theorem directions (v : Option Bool → ℂ) :
    traceless v =
      (v (some false) + 3/4 * v none) • top +
      (-v (some true) + 4/3 * v none) • (weyl.val * top * star weyl.val) +
      (-25/12 * v none) • (tilt.val * top * star tilt.val) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two,
    star_eq_conjTranspose,Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [traceless,top,tilt,weyl,map_ofNat] <;> ring

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.directions
#print axioms JSP1038.Direct.ComplexVector.first
#print axioms JSP1038.Direct.ComplexVector.second
#print axioms JSP1038.Direct.ComplexVector.plus_right
#print axioms JSP1038.Direct.ComplexVector.minus_right
