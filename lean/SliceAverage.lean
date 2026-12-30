import SliceChart

/-! Adapt the existing partition argument to archimedean gluing. The
right-level property is proved before applying the gluing criterion. -/
noncomputable section
namespace JSP1038.Adelic.Sections.ArchComplex
open Filter Topology Function
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K] {U : Level K} {A : ArchComplex K} {k : ℕ}

namespace SliceChart
variable {w : Cutoff U} (C : SliceChart A U k w)

theorem multiply_shift (γ : (RationalGroup K)) (v : (sectionRep U (A.X k))) :
    ∃ u, ∀ x, C.ev u x = w.w (γ⁻¹ • Adelic.mk U x) • C.ev v x := by
  obtain ⟨u,h⟩ := C.multiply (((sectionRep U (A.X k))).ρ γ⁻¹ v)
  refine ⟨((sectionRep U (A.X k))).ρ γ u,fun x => ?_⟩
  rw [C.left,h,C.left,inv_inv,← mul_assoc,← diag_mul,mul_inv_cancel,diag_one,one_mul,act_mk]

def weighted (F : (RationalGroup K) → (sectionRep U (A.X k))) (x : G K) : C.B :=
  ∑ᶠ γ : (RationalGroup K), w.w (γ⁻¹ • Adelic.mk U x) • C.ev (F γ) x

theorem finiteSum (F : (RationalGroup K) → (sectionRep U (A.X k))) (x : G K) (S : Finset ((RationalGroup K)))
    (h : ∀ γ, γ ∉ S → w.w (γ⁻¹ • Adelic.mk U x) = 0) :
    C.weighted F x = ∑ γ ∈ S, w.w (γ⁻¹ • Adelic.mk U x) • C.ev (F γ) x := by
  apply finsum_eq_sum_of_support_subset
  intro γ ne
  by_contra e
  exact ne (by dsimp only; rw [h γ e,zero_smul])

theorem represent (F : (RationalGroup K) → (sectionRep U (A.X k))) : C.weighted F ∈ Set.range C.ev := by
  apply C.assemble
  · intro a b hab x
    unfold weighted
    apply finsum_congr
    intro γ
    rw [same_base a b hab x,C.right (F γ) a b hab x]
  intro a
  apply C.glue
  intro x
  choose u hu using fun γ => C.multiply_shift γ (F γ)
  obtain ⟨S,hS⟩ := w.locallyFinite (Adelic.mk U (a,x))
  let v := ∑ γ ∈ S, u γ
  refine ⟨v.val a,?_⟩
  have c : Continuous (fun y : Gi K => Adelic.mk U (a,y)) :=
    (mk_open U).continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [(c.tendsto x).eventually hS] with y hy
  intro b hb
  have e : Adelic.mk U (a,y*b) = Adelic.mk U (a,y) := by
    symm
    apply Quot.sound
    exact ⟨(1,b),U.val.one_mem,hb,by simp⟩
  change C.ev (∑ γ ∈ S, u γ) (a,y*b) = C.weighted F (a,y*b)
  rw [C.finiteSum F (a,y*b) S (by rw [e]; exact hy),map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun γ _ => hu γ (a,y*b)

def sum (F : (RationalGroup K) → (sectionRep U (A.X k))) : (sectionRep U (A.X k)) := (C.represent F).choose

theorem eval_sum (F : (RationalGroup K) → (sectionRep U (A.X k))) (x : G K) : C.ev (C.sum F) x = C.weighted F x :=
  congrFun (C.represent F).choose_spec x

theorem add (F H : (RationalGroup K) → (sectionRep U (A.X k))) : C.sum (F+H) = C.sum F + C.sum H := by
  apply C.inj
  funext x
  obtain ⟨S,hS⟩ := w.locallyFinite (Adelic.mk U x)
  have e := hS.self_of_nhds
  rw [map_add,Pi.add_apply,eval_sum,eval_sum,eval_sum,C.finiteSum _ x S e,
    C.finiteSum _ x S e,C.finiteSum _ x S e,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,map_add,smul_add]

theorem constant (v : (sectionRep U (A.X k))) : C.sum (fun _ => v) = v := by
  apply C.inj
  funext x
  obtain ⟨S,hS⟩ := w.locallyFinite (Adelic.mk U x)
  have e := hS.self_of_nhds
  have t := w.partition (Adelic.mk U x)
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun i hi => by
    by_contra ne; exact hi (e i ne))] at t
  rw [eval_sum,C.finiteSum _ x S e,← Finset.sum_smul,t,one_smul]

theorem equivariant (F : (RationalGroup K) → (sectionRep U (A.X k))) (γ : (RationalGroup K)) :
    C.sum (fun δ => ((sectionRep U (A.X k))).ρ γ (F (γ⁻¹ * δ))) = ((sectionRep U (A.X k))).ρ γ (C.sum F) := by
  apply C.inj
  funext x
  rw [C.left,eval_sum,eval_sum,weighted,weighted,← finsum_comp_equiv (Equiv.mulLeft γ)]
  refine finsum_congr fun δ => ?_
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left,C.left,mul_inv_rev,mul_smul,act_mk]

def average : A.Average U k where
  sum := {
    toFun := C.sum
    map_zero' := C.constant 0
    map_add' := C.add }
  const := C.constant
  equiv := C.equivariant

end SliceChart

def of_slices (T : A.Truncation U) (w : Cutoff U)
    (C : ∀ k, SliceChart A U k w) : A.Charts U :=
  ⟨T,fun k => (C k).average⟩
end JSP1038.Adelic.Sections.ArchComplex
#print axioms JSP1038.Adelic.Sections.ArchComplex.SliceChart.represent
#print axioms JSP1038.Adelic.Sections.ArchComplex.of_slices
