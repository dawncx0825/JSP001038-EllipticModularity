import JSP1038.Coefficients
noncomputable section
namespace JSP1038.Period
open CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] [NumberField K] {U L : Level K} {n : ℕ}

def push (n : ℕ) (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) : Ch L n →ₗ[ℚ] Ch U n :=
  Finsupp.llift _ ℚ ℚ _ fun s => Finsupp.single (s ≫ p) 1

theorem push_face (n : ℕ) (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) :
    (face U n).comp (push (n+1) p) = (push n p).comp (face L n) := by
  apply (Finsupp.llift _ ℚ ℚ _).symm.injective
  funext s
  simp only [Finsupp.llift_symm_apply,LinearMap.comp_apply,push,face,on_one,
    map_sum,map_smul,Category.assoc]

def pushZ (n : ℕ) (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) : Z L n →ₗ[ℚ] Z U n :=
  ((push n p).comp (Z L n).subtype).codRestrict _ (by
    cases n with
    | zero => exact fun _ => Submodule.mem_top
    | succ k =>
      intro z
      have h := DFunLike.congr_fun (push_face k p) z.val
      rw [LinearMap.comp_apply,LinearMap.comp_apply,
        show face L k z.val = 0 from z.property,map_zero] at h
      exact h)

def pushH (n : ℕ) (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) : H L n →ₗ[ℚ] H U n :=
  (bd L n).mapQ (bd U n) (pushZ n p) (by
    rintro _ ⟨z,rfl⟩
    exact ⟨push _ p z,Subtype.ext (DFunLike.congr_fun (push_face n p) z)⟩)

theorem change (p : TopCat.of (Y L) ⟶ TopCat.of (Y U)) (x : HQ U n) (t : H L n) :
    universal L n (hPull n p x) t = universal U n x (pushH n p t) := by
  obtain ⟨c,rfl⟩ := (boundaries U n).mkQ_surjective x
  obtain ⟨z,rfl⟩ := (bd L n).mkQ_surjective t
  have h : ev L n (pullC p c.val) = (ev U n c.val).comp (push n p) := by
    apply (ev L n).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext s
    change c.val (s ≫ p) = ev U n c.val (push n p (Finsupp.single s 1))
    rw [push,on_one,ev,on_one]
  exact DFunLike.congr_fun h z.val

def periods (U : Level K) (n : ℕ) [FiniteDimensional ℚ (H U n)] :
    HC U n ≃ₗ[ℂ] complexDual (H U n) :=
  ((universal U n).baseChange ℚ ℂ _ _).trans dualIso

theorem periods_apply [FiniteDimensional ℚ (H U n)] (z : ℂ) (x : HQ U n) (t : H U n) :
    periods U n (z ⊗ₜ[ℚ] x) t = z * (universal U n x t : ℂ) := by
  change extendDual _ ((universal U n).toLinearMap.baseChange ℂ (z ⊗ₜ[ℚ] x)) t = _
  rw [LinearMap.baseChange_tmul,extend_tmul]; rfl

theorem natural [FiniteDimensional ℚ (H U n)] [FiniteDimensional ℚ (H L n)]
    (g : Gf K) (a : Fits U L g) (x : HC U n) (t : H L n) :
    periods L n (changeLevel n g a x) t = periods U n x (pushH n (rightMap g a) t) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hx,hy]
  | tmul z x =>
    rw [changeLevel,LinearMap.baseChange_tmul,periods_apply,periods_apply,change]
end JSP1038.Period
