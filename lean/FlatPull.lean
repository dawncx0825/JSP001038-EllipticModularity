import FlatForms

noncomputable section
namespace JSP1038.Flat.Domain
open Set Topology Filter ArtinSoluble.X.PoincareLemmaSymmetricSpace
open scoped ContDiff Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {C : Domain E}

theorem smooth_comp :
    ContDiff ℝ ∞ (fun z : Coeff E n × (E →L[ℝ] E) => z.1.compContinuousLinearMap z.2) := by
  apply smooth_of_apply
  intro v
  have h : ∀ u, ContDiff ℝ ∞ (fun z : Coeff E n × (E →L[ℝ] E) => z.1 u) :=
    fun u => (ContinuousAlternatingMap.apply ℝ E ℂ u).contDiff.comp contDiff_fst
  exact smooth_apply (α := Prod.fst) h (v := fun i z => z.2 (v i))
    (fun i => contDiff_snd.clm_apply contDiff_const)

structure Change (C : Domain E) where
  f : E → E
  maps : MapsTo f C.U C.U
  sm : ∀ x ∈ C.U, ContDiffAt ℝ ∞ f x

namespace Change
variable (T : Change C)

def trans (a : C.forms n) (x : E) :=
  (a.val (T.f x)).compContinuousLinearMap (fderiv ℝ T.f x)

theorem regular (a : C.forms n) (x : E) (h : x ∈ C.U) :
    ContDiffAt ℝ ∞ (T.trans a) x :=
  smooth_comp.contDiffAt.comp x (((a.property.1 _ (T.maps h)).comp x (T.sm x h)).prodMk
    ((T.sm x h).fderiv_right (m := ∞) (by simp)))

def pull (n : ℕ) : Module.End ℂ (C.forms n) where
  toFun a := C.restrict _ (T.regular a)
  map_add' a b := by
    apply C.eq_inside
    intro x h
    change (C.restrict _ (T.regular (a+b))).val x =
      (C.restrict _ (T.regular a)).val x + (C.restrict _ (T.regular b)).val x
    rw [restrict_eval _ _ _ h,restrict_eval _ _ _ h,restrict_eval _ _ _ h]
    rfl
  map_smul' c a := by
    apply C.eq_inside
    intro x h
    change (C.restrict _ (T.regular (c • a))).val x = c • (C.restrict _ (T.regular a)).val x
    rw [restrict_eval _ _ _ h,restrict_eval _ _ _ h]
    rfl

theorem pull_eval (a : C.forms n) {x : E} (hx : x ∈ C.U) :
    (T.pull n a).val x = T.trans a x := C.restrict_eval _ (T.regular a) hx

theorem pull_d (a : C.forms n) : C.d n (T.pull n a) = T.pull (n+1) (C.d n a) := by
  apply C.eq_inside
  intro x h
  have e : (T.pull n a).val =ᶠ[𝓝 x] T.trans a := by
    filter_upwards [C.op.mem_nhds h] with y hy
    exact T.pull_eval a hy
  rw [C.d_eval _ h,e.extDeriv_eq,T.pull_eval _ h]
  unfold trans
  rw [C.d_eval _ (T.maps h)]
  exact extDeriv_pullback ((a.property.1 _ (T.maps h)).differentiableAt (by simp)) (T.sm x h) (by simp)

end Change
end JSP1038.Flat.Domain
#print axioms JSP1038.Flat.Domain.Change.pull_d
