import Split
import JSP1038.Tangent

/-! A separating tangent direction in each compact model, and tensorization
of the corresponding local maps. -/
noncomputable section
namespace JSP1038.Probe
open Compact Tangent Matrix PiTensorProduct
open scoped TensorProduct
set_option maxHeartbeats 3000000

def turn : SO :=
  ⟨!![3/5,-4/5;4/5,3/5],by
    rw [mem_specialUnitaryGroup_iff,mem_orthogonalGroup_iff,det_fin_two]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
    · norm_num⟩

theorem rotated :
    symmetric turn (Pi.single false 1) =
      (-7/25 : ℂ) • (Pi.single false 1 : Bool → ℂ) +
      (24/25 : ℂ) • (Pi.single true 1 : Bool → ℂ) := by
  have h : rotation turn = !![3/5,-4/5;4/5,3/5] := by
    ext i j
    change Complex.ofReal (turn.val i j) = _
    fin_cases i <;> fin_cases j <;> norm_num [turn]
  change Tangent.row (rotation turn * plane (Pi.single false 1) * rotation turn⁻¹) = _
  rw [rotation_inv,h]
  funext i
  cases i <;> norm_num [Tangent.row,plane,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Pi.single_apply]

def realEval : maps symmetric →ₗ[ℂ] (SO → ℂ) where
  toFun f g := f.val g (Pi.single false 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem real_inj : Function.Injective realEval := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h₁ : f.val 1 (Pi.single false 1) = 0 := congrFun hf 1
  have h₂ : f.val turn (Pi.single false 1) = 0 := congrFun hf turn
  rw [at_one,rotated,map_add,map_smul,map_smul,h₁,smul_zero,zero_add,smul_eq_mul] at h₂
  apply (evaluation symmetric).injective
  rw [map_zero]
  apply (Pi.basisFun ℂ Bool).ext
  intro i
  rw [Pi.basisFun_apply]
  cases i
  · exact h₁
  · exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)

def complexEval : induced torus weight adjoint →ₗ[ℂ] (SU → ℂ) where
  toFun f g := f.val.val g (Pi.single (some false) 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complex_inj : Function.Injective complexEval := by
  intro f g h
  exact (oneLine torus weight adjoint weights regular).injective (congrFun h 1)

variable {I : Type} {Y Z : I → Type} [∀ i, AddCommGroup (Y i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Y i)] [∀ i, Module ℂ (Z i)]

theorem tensor_inj (p : ∀ i, Y i →ₗ[ℂ] Z i) (h : ∀ i, Function.Injective (p i)) :
    Function.Injective (PiTensorProduct.map p) := by
  choose q hq using fun i =>
    LinearMap.exists_leftInverse_of_injective (p i) (LinearMap.ker_eq_bot.mpr (h i))
  apply Function.LeftInverse.injective (g := PiTensorProduct.map q)
  intro u
  induction u using PiTensorProduct.induction_on with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul_tprod c x =>
    rw [map_smul,map_smul,map_tprod,map_tprod]
    congr 2
    funext i
    exact LinearMap.congr_fun (hq i) (x i)

theorem map_inj {A B C D : Type} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] [AddCommMonoid D]
    [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module ℂ D]
    (f : A →ₗ[ℂ] B) (g : C →ₗ[ℂ] D)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  let : AddCommGroup A := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup B := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  apply Function.LeftInverse.injective (g := TensorProduct.map p q)
  intro u
  induction u using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add,map_add,a,b]
  | tmul x y =>
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul,← LinearMap.comp_apply p f,
      ← LinearMap.comp_apply q g,hp,hq]
    rfl

variable {K : Type} [Field K] [NumberField K]
variable (V : Rv K ⊕ Cv K → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

structure Local where
  real : ∀ i : Rv K, (arch K).RW i →ₗ[ℂ] V (.inl i)
  complex : ∀ j : Cv K, (arch K).CW j →ₗ[ℂ] V (.inr j)
  real_read : ∀ i x y, real i x = real i y → realEval x = realEval y
  complex_read : ∀ j x y, complex j x = complex j y → complexEval x = complexEval y

variable {V} (L : Local V)
namespace Local

def globalMap : (arch K).W →ₗ[ℂ] Split.C V :=
  (Split.combine V).comp (TensorProduct.map (PiTensorProduct.map L.complex)
    (PiTensorProduct.map L.real) ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap)

theorem global_inj : Function.Injective L.globalMap := by
  have a := tensor_inj L.real fun i _ _ e => real_inj (L.real_read i _ _ e)
  have b := tensor_inj L.complex fun j _ _ e => complex_inj (L.complex_read j _ _ e)
  have hc : Function.Injective (Split.combine V) := by
    apply Function.LeftInverse.injective (g := Split.separate V)
    exact fun u => LinearMap.congr_fun (Split.recover V) u
  exact hc.comp ((map_inj _ _ b a).comp (TensorProduct.comm ℂ _ _).injective)
end Local
end JSP1038.Probe
#print axioms JSP1038.Probe.real_inj
#print axioms JSP1038.Probe.complex_inj
#print axioms JSP1038.Probe.Local.global_inj
