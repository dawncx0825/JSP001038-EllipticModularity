import SiegelArch

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def lower {R : Type} [CommRing R] (a : R) : GL (Fin 2) R :=
  ⟨!![1,0;a,1],!![1,0;-a,1],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]⟩

theorem lower_cont : Continuous (lower (R := AF K)) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lower] <;> fun_prop
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lower] <;> fun_prop

theorem lower_finite (a : K) :
    (JSP1038.diagonal (lower a)).1 = lower (algebraMap K (AF K) a) := by
  apply GeneralLinearGroup.ext
  intro i j
  change algebraMap K (AF K) ((lower a).val i j) = _
  fin_cases i <;> fin_cases j <;> simp [lower]

theorem lower_arch (a : K) (v : InfinitePlace K) :
    evalArch v (JSP1038.diagonal (lower a)).2 = !![1,0;v.embedding a,1] := by
  ext i j
  rw [eval_entry]
  fin_cases i <;> fin_cases j <;> simp [lower]

theorem shear_add (a : K) (v : InfinitePlace K) (x : Gi K) :
    shear (evalArch v ((JSP1038.diagonal (lower a)).2 * x)) =
      shear (evalArch v x) + v.embedding a := by
  rw [map_mul,lower_arch]
  have h := shear_lower !![1,0;v.embedding a,1] _ (by simp [det_fin_two]) (eval_det v x) rfl
  change v.embedding a = (1 : ℂ) * shear (!![1,0;v.embedding a,1] * evalArch v x) -
    1 * shear (evalArch v x) at h
  rw [one_mul,one_mul] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.lower_cont
#print axioms JSP1038.Siegel.lower_arch
#print axioms JSP1038.Siegel.shear_add
