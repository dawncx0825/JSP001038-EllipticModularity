import JSP1038.Levels
import Mathlib.Algebra.Colimit.Module
/- Copyright (c) 2021 Joël Riou. All rights reserved.
Authors of the source argument: Joël Riou, Adam Topaz, Johan Commelin.
The Apache 2.0 license text is reproduced in GLN-LICENSE. -/

/-!
Rational singular cohomology at an actual compact open level, then complexification.
The cancellation argument is adapted to cochains from Mathlib's
AlgebraicTopology/AlternatingFaceMapComplex.lean, AlternatingFaceMapComplex.d_squared
(Apache 2.0). The remaining maps use the right translations of JSP1038.Transport.
-/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace JSP1038
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] {U V L : Level K} {n : ℕ}

def deltaQ (U : Level K) (n : ℕ) : Cochain U n →ₗ[ℚ] Cochain U (n+1) where
  toFun := coboundary
  map_add' := by intros; funext; simp [coboundary, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    funext s
    simp only [coboundary, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

abbrev AllCochains (X : TopCat.{0}) (n : ℕ) := (Simplex n ⟶ X) → ℚ

def deltaX {X : TopCat.{0}} {n : ℕ} (a : AllCochains X n) : AllCochains X (n+1) :=
  fun s => ∑ i : Fin (n+2), (-1 : ℚ)^i.val * a (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ s)

theorem deltaX_sq {X : TopCat.{0}} (a : AllCochains X n) : deltaX (deltaX a) = 0 := by
  funext s
  change deltaX (deltaX a) s = 0
  unfold deltaX
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := {p : P | p.2.val ≤ p.1.val}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let f : ∀ p : P, p ∈ S → P := fun p h =>
    (p.2.castLT (lt_of_le_of_lt (Finset.mem_filter.mp h).2 p.1.isLt), p.1.succ)
  apply Finset.sum_bij f
  · intro p hp
    simp [S, f, Finset.compl_filter] at hp ⊢
    omega
  · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
    rw [Prod.mk_inj]
    exact ⟨by simpa [f] using! congr_arg Prod.snd e,
      by simpa [f, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst e)⟩
  · rintro ⟨i,j⟩ h
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at h
    have ne : j ≠ 0 := by rintro rfl; simp at h
    refine ⟨(j.pred ne,i.castSucc), ?_, ?_⟩
    · simpa [S] using! Nat.le_sub_one_of_lt h
    · simp only [f, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i,j⟩ h
    have hj : j ≤ i.castSucc := (Finset.mem_filter.mp h).2
    simp only [f, Fin.val_castLT, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_neg,
      ← Category.assoc, ← Functor.map_comp, SimplexCategory.δ_comp_δ'' hj]
    exact mul_left_comm _ _ _

theorem deltaQ_sq (a : Cochain U n) : deltaQ U (n+1) (deltaQ U n a) = 0 :=
  deltaX_sq (X := TopCat.of (Y U)) a

def cocycles (U : Level K) (n : ℕ) := LinearMap.ker (deltaQ U n)

def boundaries (U : Level K) : (n : ℕ) → Submodule ℚ (cocycles U n)
  | 0 => ⊥
  | n+1 => LinearMap.range ((deltaQ U n).codRestrict (cocycles U (n+1)) deltaQ_sq)

/-- Ordinary unnormalised singular cohomology, including degree zero. -/
abbrev HQ (U : Level K) (n : ℕ) := (cocycles U n) ⧸ boundaries U n
abbrev HC (U : Level K) (n : ℕ) := ℂ ⊗[ℚ] HQ U n

def cocyclePull (n : ℕ) (p : TopCat.of (Y V) ⟶ TopCat.of (Y U)) :
    cocycles U n →ₗ[ℚ] cocycles V n where
  toFun a := ⟨pullC p a.val,closed_pull _ _ a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hPull (n : ℕ) (p : TopCat.of (Y V) ⟶ TopCat.of (Y U)) :
    HQ U n →ₗ[ℚ] HQ V n :=
  (boundaries U n).mapQ (boundaries V n) (cocyclePull n p) (by
    cases n with
    | zero => exact bot_le
    | succ m =>
      intro x hx
      obtain ⟨b,rfl⟩ := hx
      refine ⟨pullC p b, ?_⟩
      apply Subtype.ext
      exact naturality p b)

def changeLevel (n : ℕ) (g : Gf K) (h : Fits U V g) : HC U n →ₗ[ℂ] HC V n :=
  (hPull n (rightMap g h)).baseChange ℂ

theorem rightMap_ext (p q : TopCat.of (Y V) ⟶ TopCat.of (Y U))
    (h : ∀ x : G K, p (point V x) = q (point V x)) : p = q := by
  ext x
  exact Quot.inductionOn x h

theorem changeLevel_comp (g h : Gf K) (a : Fits V L g) (b : Fits U V h)
    (c : Fits U L (g*h)) (x : HC U n) :
    changeLevel n g a (changeLevel n h b x) = changeLevel n (g*h) c x := by
  have e : rightMap (g*h) c = rightMap g a ≫ rightMap h b := by
    apply rightMap_ext
    intro y
    change point U (y * (g*h,1)) = point U (y * (g,1) * (h,1))
    rw [mul_assoc, show ((g,1) : G K) * (h,1) = (g*h,1) by simp]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul z x =>
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (boundaries U n) x
    simp only [changeLevel, LinearMap.baseChange_tmul, e]
    rfl

theorem fits_one (h : V.val ≤ U.val) : Fits U V 1 := by
  intro u hu
  simpa using h hu

theorem changeLevel_id (x : HC U n) :
    changeLevel n 1 (fits_one (le_refl U.val)) x = x := by
  have e : rightMap 1 (fits_one (le_refl U.val)) = 𝟙 _ := by
    apply rightMap_ext
    intro y
    change point U (y * 1) = point U y
    rw [mul_one]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul z x =>
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (boundaries U n) x
    simp only [changeLevel, LinearMap.baseChange_tmul, e]
    rfl
end JSP1038
