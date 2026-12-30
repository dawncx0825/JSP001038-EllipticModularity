import FlatForms

noncomputable section
namespace JSP1038.Flat.Domain
open Set Topology Filter ContinuousAlternatingMap
open scoped ContDiff Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Domain E)

def scalar (a : C.forms 0) (x : E) : ℂ := a.val x 0

theorem recover (a : C.forms 0) : a.val =
    fun x => constOfIsEmpty ℝ E (Fin 0) (C.scalar a x) :=
  funext fun x => ((constOfIsEmptyLIE ℝ E ℂ (Fin 0)).apply_symm_apply (a.val x)).symm

theorem degree_zero (a : C.forms 0) (h : C.d 0 a = 0)
    {x y : E} (hx : x ∈ C.U) (hy : y ∈ C.U) : C.scalar a x = C.scalar a y := by
  have st : StarConvex ℝ (0 : E) C.U :=
    starConvex_zero_iff.mpr fun z hz t ht hs => C.radial z hz t ⟨ht,hs⟩
  refine C.op.is_const_of_fderiv_eq_zero (st.isPathConnected C.origin).isConnected.isPreconnected
    (𝕜 := ℝ) ?_ ?_ hx hy
  · intro z hz
    exact ((constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
      z ((a.property.1 z hz).differentiableAt (by simp))).differentiableWithinAt
  · intro z hz
    have e : extDeriv a.val z = 0 := by rw [← C.d_eval a hz,h]; rfl
    rw [C.recover a,extDeriv_constOfIsEmpty] at e
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun e (fun _ => v)

def constant (c : ℂ) : C.forms 0 :=
  C.restrict (fun _ => constOfIsEmpty ℝ E (Fin 0) c) (fun _ _ => contDiffAt_const)

theorem constant_eval (c : ℂ) {x : E} (hx : x ∈ C.U) : C.scalar (C.constant c) x = c := by
  unfold scalar constant
  rw [C.restrict_eval _ _ hx]
  rfl

theorem constant_closed (c : ℂ) : C.d 0 (C.constant c) = 0 := by
  apply C.eq_inside
  intro x hx
  have e : (C.constant c).val =ᶠ[𝓝 x] fun _ => constOfIsEmpty ℝ E (Fin 0) c := by
    filter_upwards [C.op.mem_nhds hx] with y hy
    unfold constant
    rw [C.restrict_eval _ _ hy]
  rw [C.d_eval _ hx,e.extDeriv_eq]
  simp [extDeriv]
  exact map_zero (alternatizeUncurryFinCLM ℝ E ℂ (n := 0))

end JSP1038.Flat.Domain
#print axioms JSP1038.Flat.Domain.degree_zero
#print axioms JSP1038.Flat.Domain.constant_closed
