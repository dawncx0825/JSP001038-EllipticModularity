import FlatForms

noncomputable section
namespace JSP1038.Flat.Domain
open Set Topology Filter ArtinSoluble.X.PoincareLemmaSymmetricSpace
open scoped ContDiff Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Domain E) {n : ℕ}

theorem square (a : C.forms n) : C.d (n+1) (C.d n a) = 0 := by
  apply C.eq_inside
  intro x hx
  rw [d_eval _ _ hx]
  have h : (C.d n a).val =ᶠ[𝓝 x] extDeriv a.val := by
    filter_upwards [C.op.mem_nhds hx] with y hy
    exact C.d_eval a hy
  rw [h.extDeriv_eq,extDeriv_extDeriv_apply (a.property.1 x hx) (by simp)]
  rfl

theorem poincare (a : C.forms (n+1)) (h : C.d (n+1) a = 0) :
    a ∈ Set.range (C.d n) := by
  have cl (y : E) (hy : y ∈ C.U) : extDeriv a.val y = 0 := by
    rw [← C.d_eval a hy,h]; rfl
  obtain ⟨b,hb⟩ := flat C.op C.radial a.property.1 cl
  let β := C.restrict b (fun y hy => (hb y hy).1)
  refine ⟨β,C.eq_inside fun y hy => ?_⟩
  have e : β.val =ᶠ[𝓝 y] b := by
    filter_upwards [C.op.mem_nhds hy] with z hz
    exact C.restrict_eval b (fun y hy => (hb y hy).1) hz
  rw [C.d_eval β hy,e.extDeriv_eq]
  exact (hb y hy).2

end JSP1038.Flat.Domain
#print axioms JSP1038.Flat.Domain.square
#print axioms JSP1038.Flat.Domain.poincare
