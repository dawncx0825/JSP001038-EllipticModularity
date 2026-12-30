import CuspParabolic
import CuspUnit

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

variable {U : Level K} {x : Gf K}

theorem powers_finite (g : Borel K) (h : x⁻¹ * (finitePart g * x) ∈ U.val) (i : Fin 2)
    (n : ℕ) : algebraMap K (AF K) (diagEntry i g ^ n) ∈
      entriesOf (({x} * (U.val : Set (Gf K))) * {x⁻¹}) := by
  rw [← map_pow]
  apply (control_entries (g := (g^n).val) ?_).2 i i
  change finitePart (g^n) ∈ _
  refine ⟨_,⟨_,rfl,_,U.val.pow_mem h n,rfl⟩,_,rfl,?_⟩
  have q := conj_pow (a := x⁻¹) (b := finitePart g) (i := n)
  rw [inv_inv,mul_assoc] at q
  rw [q,map_pow]
  group

theorem stable_rise (g : Borel K) (h : x⁻¹ * (finitePart g * x) ∈ U.val) :
    rise g = 0 := by
  have m := U.val.inv_mem h
  have k : x⁻¹ * (finitePart g⁻¹ * x) ∈ U.val := by
    simpa only [map_inv,_root_.mul_inv_rev,inv_inv,mul_assoc] using m
  have r (i : Fin 2) : ∑ v : InfinitePlace K, (v.mult : ℝ) *
      Real.log (v (diagEntry i g)) = 0 := by
    have e := compact_unit (compact_entries ((isCompact_singleton.mul U.property.2).mul
      isCompact_singleton)) _ _ (diag_inv_entry i g) (powers_finite g h i)
        (powers_finite g⁻¹ k i)
    have l := congrArg Real.log e
    rw [Real.log_one,Real.log_prod (fun v _ => pow_ne_zero _
      (InfinitePlace.pos_iff.mpr (diag_ne i g)).ne')] at l
    simpa only [Real.log_pow] using l
  simp only [rise,shiftVal,mul_sub,Finset.sum_sub_distrib,r,sub_zero]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.powers_finite
#print axioms JSP1038.Siegel.stable_rise
