import RationalSlice

/-! Cancel the finite determinant twist by a smooth archimedean weight
on the actual product of the completions. -/
noncomputable section
namespace JSP1038.Realization.Model
open NumberField Matrix Adelic FiniteTensor
set_option maxHeartbeats 5600000
variable {K : Type} [Field K] [NumberField K]

def scaleArch : Gi K →* ℂ where
  toFun g := Real.sqrt (∏ v : InfinitePlace K, ‖(g v).val.det‖ ^ v.mult)
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply,Units.val_mul,Matrix.det_mul,norm_mul,mul_pow,Finset.prod_mul_distrib]
    rw [Real.sqrt_mul (Finset.prod_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _)),Complex.ofReal_mul]

theorem at_rat (γ : RationalGroup K) (w : FinitePlace K) :
    half w.maximalIdeal (atPlace w.maximalIdeal (finiteDiag γ)) =
      (Real.sqrt (w γ.val.det) : ℂ) := by
  rw [← FinitePlace.norm_embedding_eq, RingHom.map_det]
  rfl

theorem scale_rat (γ : RationalGroup K) :
    scaleFinite (finiteDiag γ) = (Real.sqrt (∏ᶠ w : FinitePlace K, w γ.val.det) : ℂ) := by
  classical
  change (∏ᶠ w, half w (atPlace w (finiteDiag γ))) = _
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum]
  have e : (fun w : FinitePlace K =>
      half (FinitePlace.equivHeightOneSpectrum w)
        (atPlace (FinitePlace.equivHeightOneSpectrum w) (finiteDiag γ))) =
      fun w : FinitePlace K => (Real.sqrt (w γ.val.det) : ℂ) :=
    funext (at_rat γ)
  rw [e]
  have q := FinitePlace.hasFiniteMulSupport (GeneralLinearGroup.det_ne_zero γ)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := q.toFinset) (by
        intro w h
        apply q.mem_toFinset.mpr
        intro e
        change w γ.val.det = 1 at e
        apply h
        simp [e]),
      finprod_eq_prod _ q, Real.sqrt_prod _ (fun v _ => v.val.nonneg _), Complex.ofReal_prod]

theorem arch_rat (γ : RationalGroup K) :
    scaleArch (JSP1038.diagonal γ).2 =
      (Real.sqrt (∏ v : InfinitePlace K, v γ.val.det ^ v.mult) : ℂ) := by
  change (Real.sqrt (∏ v : InfinitePlace K,
    ‖((algebraMap K v.Completion).mapMatrix γ.val).det‖ ^ v.mult) : ℂ) = _
  congr 2
  apply Finset.prod_congr rfl
  intro v _
  rw [← RingHom.map_det]
  exact congrArg (· ^ v.mult) (InfinitePlace.Completion.norm_coe v
    ((WithAbs.equiv v.val).symm γ.val.det))

theorem norm_rat (γ : RationalGroup K) :
    scaleArch (JSP1038.diagonal γ).2 * scaleFinite (finiteDiag γ) = 1 := by
  rw [arch_rat,scale_rat,← Complex.ofReal_mul,
    ← Real.sqrt_mul (Finset.prod_nonneg (fun v _ => pow_nonneg (v.val.nonneg _) _)),
    prod_abs_eq_one (GeneralLinearGroup.det_ne_zero γ),Real.sqrt_one,Complex.ofReal_one]

theorem weight_eq (γ : RationalGroup K) (x : Gi K) :
    scaleArch ((JSP1038.diagonal γ⁻¹).2 * x) =
      scaleArch x * scaleFinite (finiteDiag γ) := by
  have h : (JSP1038.diagonal γ⁻¹).2 = (JSP1038.diagonal γ).2⁻¹ := by
    funext v
    exact map_inv (GeneralLinearGroup.map (algebraMap K v.Completion)) _
  rw [map_mul,h,mul_comm (scaleArch x),← mul_one (scaleArch ((JSP1038.diagonal γ).2⁻¹)),
    ← norm_rat γ,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.weight_eq
