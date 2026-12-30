import JSP1038.Gluing

/-! Put scalar extension on the outside of the direct limit, as in the conjecture. -/
noncomputable section
namespace JSP1038
open scoped Classical TensorProduct
set_option maxHeartbeats 900000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {U L : Level K}

abbrev stageQ (K : Type) [Field K] [NumberField K] (n : ℕ) (i : Ix K) :=
  HQ (OrderDual.ofDual i) n

def transitionQ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (i j : Ix K) (h : i ≤ j) : stageQ K n i →ₗ[ℚ] stageQ K n j :=
  hPull n (rightMap 1 (fits_one h))

abbrev rationalDegree (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  Module.DirectLimit (stageQ K n) (transitionQ K n)

abbrev Target (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  ℂ ⊗[ℚ] rationalDegree K n

def iQ (U : Level K) (n : ℕ) : HQ U n →ₗ[ℚ] rationalDegree K n :=
  Module.DirectLimit.of ℚ (Ix K) (stageQ K n) (transitionQ K n) (OrderDual.toDual U)

theorem iQ_refine (h : L.val ≤ U.val) (x : HQ U n) :
    iQ L n (hPull n (rightMap 1 (fits_one h)) x) = iQ U n x :=
  Module.DirectLimit.of_f (f := transitionQ K n) (i := OrderDual.toDual U)
    (j := OrderDual.toDual L) (hij := h) (x := x)

def toTarget (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Degree K n →ₗ[ℂ] Target K n :=
  Module.DirectLimit.lift ℂ (Ix K) (stage K n) (transition K n)
    (fun i => (iQ (OrderDual.ofDual i) n).baseChange ℂ) (by
      intro i j h x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
      | tmul z y =>
        change (iQ _ n).baseChange ℂ ((transitionQ K n i j h).baseChange ℂ (z ⊗ₜ[ℚ] y)) =
          (iQ _ n).baseChange ℂ (z ⊗ₜ[ℚ] y)
        rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
        exact congrArg (fun t => z ⊗ₜ[ℚ] t)
          (iQ_refine (U := OrderDual.ofDual i) (L := OrderDual.ofDual j) h y))

theorem toTarget_at (z : ℂ) (x : HQ U n) :
    toTarget K n (includeAt U n (z ⊗ₜ[ℚ] x)) = z ⊗ₜ[ℚ] iQ U n x := by
  unfold toTarget includeAt
  erw [Module.DirectLimit.lift_of]
  rfl

local instance : Module ℚ (Degree K n) := Module.compHom _ (algebraMap ℚ ℂ)
local instance : IsScalarTower ℚ ℂ (Degree K n) := IsScalarTower.of_compHom ℚ ℂ _

def iC (U : Level K) (n : ℕ) : HQ U n →ₗ[ℚ] Degree K n :=
  ((includeAt U n).restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ (HQ U n) 1)

def fromQ (K : Type) [Field K] [NumberField K] (n : ℕ) :
    rationalDegree K n →ₗ[ℚ] Degree K n :=
  Module.DirectLimit.lift ℚ (Ix K) (stageQ K n) (transitionQ K n)
    (fun i => iC (OrderDual.ofDual i) n)
    (fun i j h x => include_refine (U := OrderDual.ofDual i) (V := OrderDual.ofDual j)
      h ((1 : ℂ) ⊗ₜ[ℚ] x))

def fromTarget (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Target K n →ₗ[ℂ] Degree K n :=
  (fromQ K n).liftBaseChange ℂ

theorem fromTarget_at (z : ℂ) (x : HQ U n) :
    fromTarget K n (z ⊗ₜ[ℚ] iQ U n x) = includeAt U n (z ⊗ₜ[ℚ] x) := by
  unfold fromTarget
  rw [LinearMap.liftBaseChange_tmul]
  have e : fromQ K n (iQ U n x) = includeAt U n ((1 : ℂ) ⊗ₜ[ℚ] x) := by
    unfold fromQ iQ
    erw [Module.DirectLimit.lift_of]
    rfl
  rw [e,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def commuteLimit (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Degree K n ≃ₗ[ℂ] Target K n :=
  LinearEquiv.ofLinearMap (toTarget K n) (fromTarget K n) (by
    apply LinearMap.ext
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy,map_add]
    | tmul z x =>
      have e : (toTarget K n).restrictScalars ℚ ∘ₗ fromQ K n =
          TensorProduct.mk ℚ ℂ (rationalDegree K n) 1 := by
        apply Module.DirectLimit.hom_ext
        intro i
        apply LinearMap.ext
        intro y
        change toTarget K n (fromQ K n (iQ (OrderDual.ofDual i) n y)) =
          (1 : ℂ) ⊗ₜ[ℚ] iQ (OrderDual.ofDual i) n y
        unfold fromQ
        erw [Module.DirectLimit.lift_of]
        exact toTarget_at 1 y
      change toTarget K n ((fromQ K n).liftBaseChange ℂ (z ⊗ₜ[ℚ] x)) = z ⊗ₜ[ℚ] x
      have hx : toTarget K n (fromQ K n x) = (1 : ℂ) ⊗ₜ[ℚ] x := LinearMap.congr_fun e x
      rw [LinearMap.liftBaseChange_tmul,map_smul,hx,TensorProduct.smul_tmul',smul_eq_mul,mul_one])
    (by
      apply Module.DirectLimit.hom_ext
      intro i
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add,ha,hb,map_add]
      | tmul z y =>
        change fromTarget K n (toTarget K n (includeAt (OrderDual.ofDual i) n (z ⊗ₜ[ℚ] y))) =
          includeAt (OrderDual.ofDual i) n (z ⊗ₜ[ℚ] y)
        rw [toTarget_at,fromTarget_at])

end JSP1038
