import SeriesGeneration

noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent Series AutomorphicRepresentationsGL
set_option maxHeartbeats 4500000

theorem cyclic (l : Fin 2 → ℤ) (f : Functions ℂ)
    (hf : f ∈ ArchimedeanLanglandsParameter.principalSeries
      (fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (-1/2)))
    (a : SU) (h : ∀ g, f (asGL g) = view a unitVector g) :
    Generates (ArchimedeanLanglandsParameter.principalSeries
      (fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (-1/2))) f := by
  rw [complex_eq] at hf ⊢
  apply complex_gen l hf (asGL a⁻¹)
  · apply Loc.mem_unitaryMaximalCompact.mpr
    exact (asGL a⁻¹).inv_val
  · rw [h]
    change Probe.complexEval unitVector (a * a⁻¹) ≠ 0
    rw [mul_inv_cancel,coeff]
    change ((1 : Mat) 0 0)^2 ≠ 0
    simp

theorem plus :
    Generates (ArchimedeanLanglandsParameter.principalSeries
      (fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (![1,-1] i) (-1/2)))
      (vector (RingHom.id ℂ) 1) :=
  cyclic _ _ (by simpa only [one_smul] using (both 1).1) 1 (fun g => (compact g).1)

theorem minus :
    Generates (ArchimedeanLanglandsParameter.principalSeries
      (fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (![-1,1] i) (-1/2)))
      (vector (starRingEnd ℂ) 0) :=
  cyclic _ _ (by simpa only [one_smul] using (both 1).2) weyl (fun g => (compact g).2)

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.plus
#print axioms JSP1038.Direct.ComplexVector.minus
