import JSP1038.Betti

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

open Period
variable {K : Type} [Field K] [NumberField K] {U : Level K}

theorem restrict_surj (U : Level K) (n : ℕ) : Function.Surjective (restrictC U n) := by
  intro f
  obtain ⟨g,hg⟩ := (f.comp (bd U n).mkQ).exists_extend
  let c := (evalC U n).symm g
  have e : evalC U n c = g := (evalC U n).apply_symm_apply _
  have hc : c ∈ closed U n := by
    apply LinearMap.mem_ker.mpr
    apply (evalC U _).injective
    rw [map_zero,mateC,e]
    apply LinearMap.ext
    intro z
    have a : (bd U n).mkQ (toZ U n z) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,rfl⟩
    exact (DFunLike.congr_fun hg (toZ U n z)).trans
      ((congrArg f a).trans (map_zero _))
  refine ⟨⟨c,hc⟩,LinearMap.ext fun z => ?_⟩
  obtain ⟨y,rfl⟩ := (bd U n).mkQ_surjective z
  change evalC U n c y.val = _
  rw [e]
  exact DFunLike.congr_fun hg y

theorem finite_dual (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℂ (complexDual V)] : FiniteDimensional ℚ V := by
  let b := Module.Free.chooseBasis ℚ V
  let f := fun i => castDual V (b.coord i)
  have ev (i j) : f i (b j) = if i = j then 1 else 0 := by
    change (↑(b.coord i (b j)) : ℂ) = _
    simp [Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
    split <;> simp
  have h : LinearIndependent ℂ f := by
    refine linearIndependent_iff'.mpr fun s a ha i hi => ?_
    have e := DFunLike.congr_fun ha (b i)
    simpa [LinearMap.sum_apply,LinearMap.smul_apply,ev,hi] using e
  let := h.finite
  exact Module.Finite.of_basis b

theorem finite_homology (C : FreeCover Γ U) (n : ℕ)
    [FiniteDimensional ℂ (groupCohomology C.resolutionC.M n)] :
    FiniteDimensional ℚ (H U n) := by
  have h : Function.Surjective (fromGroup C n) := by
    intro x
    obtain ⟨c,rfl⟩ := restrict_surj U n x
    exact ⟨_,fromGroup_class C c⟩
  let := FiniteDimensional.of_surjective _ h
  exact finite_dual _

end JSP1038.Descent
#print axioms JSP1038.Descent.restrict_surj
#print axioms JSP1038.Descent.finite_dual
#print axioms JSP1038.Descent.finite_homology
