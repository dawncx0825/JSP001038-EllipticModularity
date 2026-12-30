import SiegelRows

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K]

def parabolic (K : Type) [Field K] : Subgroup (RationalGroup K) where
  carrier := {g | line g 1 = 0}
  mul_mem' := by
    intro g h a b
    change g.val 0 1 = 0 at a
    change h.val 0 1 = 0 at b
    change (g.val * h.val) 0 1 = 0
    simp [mul_apply,Fin.sum_univ_two,a,b]
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) K) 0 1 = 0; simp
  inv_mem' := by
    intro g a
    by_contra n
    have k := inverse_nonzero g⁻¹ n
    rw [inv_inv] at k
    exact k a

variable [NumberField K]
abbrev Borel (K : Type) [Field K] := ↥(parabolic K)

omit [NumberField K] in
theorem diagonal_mul_entry (g h : Borel K) (i : Fin 2) :
    (g*h).val.val i i = g.val.val i i * h.val.val i i := by
  have a : g.val.val 0 1 = 0 := g.property
  have b : h.val.val 0 1 = 0 := h.property
  change (g.val.val * h.val.val) i i = _
  fin_cases i <;> simp [mul_apply,Fin.sum_univ_two,a,b]

def diagEntry (i : Fin 2) : Borel K →* K where
  toFun g := g.val.val i i
  map_one' := by change (1 : Matrix (Fin 2) (Fin 2) K) i i = 1; simp
  map_mul' g h := diagonal_mul_entry g h i

omit [NumberField K] in
theorem diag_inv_entry (i : Fin 2) (g : Borel K) : diagEntry i g * diagEntry i g⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

omit [NumberField K] in
theorem diag_ne (i : Fin 2) (g : Borel K) : diagEntry i g ≠ 0 := by
  intro z
  have h := diag_inv_entry i g
  simp [z] at h

def finitePart : Borel K →* Gf K where
  toFun g := (JSP1038.diagonal g.val).1
  map_one' := congrArg Prod.fst diag_one
  map_mul' g h := congrArg Prod.fst (diag_mul g.val h.val)

def shiftVal (g : Borel K) (v : InfinitePlace K) : ℝ :=
  Real.log (v (diagEntry 1 g)) - Real.log (v (diagEntry 0 g))

def rise (g : Borel K) := ∑ v : InfinitePlace K, (v.mult : ℝ) * shiftVal g v

omit [NumberField K] in
theorem shiftVal_mul (g h : Borel K) (v : InfinitePlace K) :
    shiftVal (g*h) v = shiftVal g v + shiftVal h v := by
  have p (i : Fin 2) (b : Borel K) : v (diagEntry i b) ≠ 0 :=
    (InfinitePlace.pos_iff.mpr (diag_ne i b)).ne'
  simp only [shiftVal,map_mul,Real.log_mul (p _ _) (p _ _)]
  ring

theorem rise_mul (g h : Borel K) : rise (g*h) = rise g + rise h := by
  simp only [rise,shiftVal_mul,mul_add,Finset.sum_add_distrib]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.diag_ne
#print axioms JSP1038.Siegel.shiftVal_mul
#print axioms JSP1038.Siegel.rise_mul
