import JSP1038.AdelicCover
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The complexified tangent modules in the compact pictures of Section 11. -/
noncomputable section
namespace JSP1038.Tangent
open Matrix
set_option maxHeartbeats 1800000
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev SU := specialUnitaryGroup (Fin 2) ℂ
abbrev SO := specialOrthogonalGroup (Fin 2) ℝ

section
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]

def transport (m : H →* Mat) (e : V →ₗ[ℂ] Mat) (p : Mat →ₗ[ℂ] V)
    (left : ∀ v, p (e v) = v)
    (stable : ∀ g v, e (p (m g * e v * m g⁻¹)) = m g * e v * m g⁻¹) :
    Representation ℂ H V where
  toFun g :=
    { toFun := fun v => p (m g * e v * m g⁻¹)
      map_add' := by intros; simp only [map_add, mul_add, add_mul]
      map_smul' := by intros; simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  map_one' := by
    ext v
    change p (m 1 * e v * m (1 : H)⁻¹) = v
    rw [inv_one, map_one, one_mul, mul_one, left]
  map_mul' g h := by
    ext v
    change p (m (g*h) * e v * m (g*h)⁻¹) =
      p (m g * e (p (m h * e v * m h⁻¹)) * m g⁻¹)
    rw [stable, _root_.mul_inv_rev, map_mul m, map_mul m]
    simp only [mul_assoc]

theorem tr (m : H →* Mat) (g : H) (x : Mat) :
    (m g * x * m g⁻¹).trace = x.trace := by
  rw [trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
end

def incl : SU →* Mat := (specialUnitaryGroup (Fin 2) ℂ).subtype

def traceless : (Option Bool → ℂ) →ₗ[ℂ] Mat where
  toFun v := !![v none, v (some false); v (some true), -v none]
  map_add' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp

def entries : Mat →ₗ[ℂ] (Option Bool → ℂ) where
  toFun x i := match i with
    | none => x 0 0
    | some false => x 0 1
    | some true => x 1 0
  map_add' := by intros; funext i; rcases i with _|(_|_) <;> rfl
  map_smul' := by intros; funext i; rcases i with _|(_|_) <;> rfl

theorem entries_left (v : Option Bool → ℂ) : entries (traceless v) = v := by
  funext i; rcases i with _|(_|_) <;> rfl

theorem reconstruct (x : Mat) (h : x.trace = 0) : traceless (entries x) = x := by
  rw [trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (eq_neg_of_add_eq_zero_right h).symm

def adjoint : Representation ℂ SU (Option Bool → ℂ) :=
  transport incl traceless entries entries_left (by
    intro g v
    apply reconstruct
    rw [tr, trace_fin_two]
    exact add_neg_cancel _)

abbrev T := {z : ℂ // z * star z = 1}

def torus (z : T) : SU :=
  ⟨Matrix.diagonal ![z.val, star z.val], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_diagonal, Fin.prod_univ_two]
    refine ⟨?_,z.property⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [star_eq_conjTranspose]
    · exact z.property
    · rw [mul_comm]; exact z.property⟩

def weight (z : T) := z.val * z.val

theorem inv_weight (z : T) : (weight z)⁻¹ = star z.val * star z.val := by
  apply inv_eq_of_mul_eq_one_right
  unfold weight
  rw [mul_mul_mul_comm, z.property, one_mul]

theorem weights (z : T) (v : Option Bool → ℂ) (i : Option Bool) :
    adjoint (torus z) v i = Compact.adjointWeight weight z i * v i := by
  let d := Matrix.diagonal ![z.val, star z.val]
  change entries (d * traceless v * star d) i = _
  have hd : star d = Matrix.diagonal ![star z.val,z.val] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d]
  rw [hd]
  rcases i with _|(_|_)
  · change (d * traceless v * Matrix.diagonal ![star z.val,z.val]) 0 0 = 1 * v none
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]
    change z.val * star z.val * v none = _
    rw [z.property]
  · change (d * traceless v * Matrix.diagonal ![star z.val,z.val]) 0 1 = weight z * v (some false)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]
    rfl
  · change (d * traceless v * Matrix.diagonal ![star z.val,z.val]) 1 0 = (weight z)⁻¹ * v (some true)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, inv_weight]
    rfl

theorem regular : ∃ t, weight t ≠ 0 ∧ weight t * weight t ≠ 1 := by
  let z : ℂ := ⟨3/5,4/5⟩
  have h : z * star z = 1 := by norm_num [z, Complex.star_def, Complex.ext_iff]
  refine ⟨⟨z,h⟩,?_,?_⟩ <;> norm_num [weight,z,Complex.ext_iff]

def complexModel : ComplexType where
  G := SU
  T := T
  δ := torus
  χ := weight
  tangent := adjoint
  weights := weights
  regular := regular

def rotation : SO →* Mat :=
  Complex.ofRealHom.mapMatrix.toMonoidHom.comp (specialOrthogonalGroup (Fin 2) ℝ).subtype

theorem rotation_inv (g : SO) : rotation g⁻¹ = (rotation g)ᵀ := by
  ext i j
  change Complex.ofReal (star g.val i j) = Complex.ofReal (g.val j i)
  simp

def plane : (Bool → ℂ) →ₗ[ℂ] Mat where
  toFun v := !![v false, v true; v true, -v false]
  map_add' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp

def row : Mat →ₗ[ℂ] (Bool → ℂ) where
  toFun x i := if i then x 0 1 else x 0 0
  map_add' := by intros; funext i; cases i <;> rfl
  map_smul' := by intros; funext i; cases i <;> rfl

theorem plane_reconstruct (x : Mat) (h : x.trace = 0) (s : xᵀ = x) : plane (row x) = x := by
  rw [trace_fin_two] at h
  have hs := congrArg (fun a : Mat => a 1 0) s
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (eq_neg_of_add_eq_zero_right h).symm | exact hs

def symmetric : Representation ℂ SO (Bool → ℂ) :=
  transport rotation plane row (by intro v; funext i; cases i <;> rfl) (by
    intro g v
    apply plane_reconstruct
    · rw [tr, trace_fin_two]
      exact add_neg_cancel _
    · have h : (plane v)ᵀ = plane v := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [rotation_inv, transpose_mul, transpose_transpose, transpose_mul, h, mul_assoc])

def quarter : SO :=
  ⟨!![0,-1;1,0],by
    rw [mem_specialUnitaryGroup_iff, mem_orthogonalGroup_iff, det_fin_two]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num⟩

theorem quarter_action (v : Bool → ℂ) : symmetric quarter v = -v := by
  have h : rotation quarter = !![0,-1;1,0] := by
    ext i j
    change Complex.ofReal (quarter.val i j) = _
    fin_cases i <;> fin_cases j <;> simp [quarter]
  change row (rotation quarter * plane v * rotation quarter⁻¹) = _
  rw [rotation_inv,h]
  funext i
  cases i <;> simp [row, plane, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

def realModel : RealType where
  G := SO
  tangent := symmetric
  quarter := ⟨quarter,quarter_action⟩

def arch (K : Type) [Field K] [NumberField K] : Arch K where
  R _ := realModel
  C _ := complexModel

open scoped TensorProduct
variable {K : Type} [Field K] [NumberField K] {U : Level K}
  {V : Type} [AddCommGroup V] [Module ℂ V]

local instance : AddCommGroup ((arch K).W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem realization (π : Representation ℂ (Gf K) V)
    (s : ∀ x, ∃ L, x ∈ invariants π L) (geo : Adelic.Geometry U)
    (P : PaperData geo.tower ((arch K).action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  Adelic.realization π s (arch K) geo P
end JSP1038.Tangent
