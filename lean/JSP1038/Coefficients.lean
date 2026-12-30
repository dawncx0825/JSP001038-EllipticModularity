import JSP1038.Cycles
noncomputable section
namespace JSP1038.Period
open CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000
variable {V : Type} [AddCommGroup V] [Module ℚ V]

abbrev complexDual (V : Type) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] ℂ

def castDual (V : Type) [AddCommGroup V] [Module ℚ V] :
    dual V →ₗ[ℚ] complexDual V where
  toFun f := (Algebra.linearMap ℚ ℂ).comp f
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp [Algebra.smul_def]

def extendDual (V : Type) [AddCommGroup V] [Module ℚ V] :
    ℂ ⊗[ℚ] dual V →ₗ[ℂ] complexDual V := (castDual V).liftBaseChange ℂ

theorem extend_tmul (z : ℂ) (f : dual V) (x : V) :
    extendDual V (z ⊗ₜ[ℚ] f) x = z * (f x : ℂ) := by
  simp [extendDual,LinearMap.liftBaseChange_tmul,castDual]

variable [FiniteDimensional ℚ V]
def recover (f : complexDual V) : ℂ ⊗[ℚ] dual V :=
  let b := Module.finBasis ℚ V
  ∑ i, f (b i) ⊗ₜ[ℚ] b.coord i

theorem extend_recover (f : complexDual V) : extendDual V (recover f) = f := by
  apply LinearMap.ext; intro x
  let b := Module.finBasis ℚ V
  have e := congrArg f (b.sum_repr x)
  simp only [map_sum,map_smul] at e
  unfold recover
  simp only [map_sum,LinearMap.sum_apply,extend_tmul,Module.Basis.coord_apply]
  refine Eq.trans ?_ e
  exact Finset.sum_congr rfl fun i _ => by simp [b,Algebra.smul_def,mul_comm]

theorem recover_extend (z : ℂ ⊗[ℚ] dual V) : recover (extendDual V z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    unfold recover at *
    simp only [LinearMap.add_apply,TensorProduct.add_tmul,Finset.sum_add_distrib]
    rw [hx,hy]
  | tmul z f =>
    let b := Module.finBasis ℚ V
    have e : (∑ i, f (b i) • b.coord i) = f := by
      apply LinearMap.ext; intro x
      have h := congrArg f (b.sum_repr x)
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply,Module.Basis.coord_apply,
        map_sum,map_smul,smul_eq_mul,mul_comm] using h
    unfold recover
    simp only [extend_tmul]
    conv_rhs => rw [← e,TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul]
    simp [b,Algebra.smul_def,mul_comm]

def dualIso : ℂ ⊗[ℚ] dual V ≃ₗ[ℂ] complexDual V :=
  LinearEquiv.ofBijective (extendDual V)
    ⟨(show Function.LeftInverse recover (extendDual V) from recover_extend).injective,
     (show Function.RightInverse recover (extendDual V) from extend_recover).surjective⟩
