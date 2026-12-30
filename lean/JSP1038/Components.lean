import JSP1038.AdelicCones

/-! Degree-zero singular cocycles on the actual cover. A function is
constant along paths exactly when it depends on finite cosets and signs. -/
noncomputable section
namespace JSP1038.Adelic.Components
open CategoryTheory NumberField SimplexCone
open JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K] {U L : Level K}

def vertex (x : X U) : Simplex 0 ⟶ TopCat.of (X U) :=
  TopCat.ofHom (ContinuousMap.const _ x)

theorem face_one (x : D 0) : face 1 x = SimplexCone.join 0 x := by
  ext i
  fin_cases i
  · have h := keep (1 : Fin 2) x 0
    rw [show (1 : Fin 2).succAbove 0 = 0 by decide] at h
    simpa using h
  · change (face 1 x).weights 1 = (SimplexCone.join 0 x).weights 1
    rw [gap,show (1 : Fin 2) = (0 : Fin 1).succ from rfl,rest]
    simp

theorem ends (c : ComplexCochains (TopCat.of (X U)) 0) (h : deltaC c = 0)
    (s : Simplex 1 ⟶ TopCat.of (X U)) :
    c (SimplexCategory.toTop₀.map (SimplexCategory.δ 0) ≫ s) =
    c (SimplexCategory.toTop₀.map (SimplexCategory.δ 1) ≫ s) := by
  have e := congrFun h s
  simpa [deltaC,Fin.sum_univ_two,sub_eq_add_neg,← sub_eq_zero] using e

theorem to_origin (c : ComplexCochains (TopCat.of (X U)) 0) (h : deltaC c = 0)
    (w : InfinitePlace K) (x : X U) :
    c (vertex x) = c (vertex (Gram.homotopy U w (0,x))) := by
  let R := Gram.retract U w
  let t := R.cones.cone 0 (vertex x)
  have e := ends c h t
  have b : SimplexCategory.toTop₀.map (SimplexCategory.δ 0) ≫ t = vertex x :=
    R.cones.base _ _
  have a : SimplexCategory.toTop₀.map (SimplexCategory.δ 1) ≫ t =
      vertex (Gram.homotopy U w (0,x)) := by
    apply TopCat.ext
    intro u
    change R.lift (vertex x).hom (face 1 u) = _
    rw [face_one,Retraction.spec]
    rfl
  rwa [a,b] at e

def Same (U : Level K) (g h : G K) : Prop :=
  g.1⁻¹*h.1 ∈ U.val ∧ ∀ v, Gram.orient v g.2 = Gram.orient v h.2

theorem same_of_mk {g h : G K} (e : mk U g = mk U h) : Same U g h :=
  ⟨(mk_eq_iff U g h).mp e |>.1,fun v =>
    congrArg Subtype.val (congrArg (Gram.orientation U v) e)⟩

theorem constant (c : ComplexCochains (TopCat.of (X U)) 0) (h : deltaC c = 0)
    {g k : G K} (e : Same U g k) : c (vertex (mk U g)) = c (vertex (mk U k)) := by
  let w : InfinitePlace K := Classical.arbitrary _
  have a : finitePart U (mk U g) = finitePart U (mk U k) := QuotientGroup.eq.mpr e.1
  have b (v) : Gram.orientation U v (mk U g) = Gram.orientation U v (mk U k) :=
    Subtype.ext (e.2 v)
  rw [to_origin c h w (mk U g),to_origin c h w (mk U k),Gram.zero_eq U w _ _ a b]

theorem same_on_simplex (s : Simplex 1 ⟶ TopCat.of (X U)) {g k : G K}
    (x y : Simplex 1) (a : s x = mk U g) (b : s y = mk U k) : Same U g k := by
  let : DiscreteTopology (Gf K ⧸ U.val) := QuotientGroup.discreteTopology U.property.1
  let : Finite Gram.Signs := (Set.finite_singleton (-1 : ℂ)).insert 1 |>.to_subtype
  have f : finitePart U (s x) = finitePart U (s y) :=
    isPreconnected_univ.constant ((Gram.finite_cont U).comp s.hom.continuous).continuousOn
      (Set.mem_univ x) (Set.mem_univ y)
  rw [a,b] at f
  refine ⟨QuotientGroup.eq.mp f,fun v => ?_⟩
  have e : Gram.orientation U v (s x) = Gram.orientation U v (s y) :=
    isPreconnected_univ.constant ((Gram.orientation_cont U v).comp s.hom.continuous).continuousOn
      (Set.mem_univ x) (Set.mem_univ y)
  rw [a,b] at e
  exact congrArg Subtype.val e

variable (B : Good U)
abbrev Coeff := ((cover B).resolutionC.M : Type)
def value (m : Coeff B) (g : G K) : ℂ :=
  (cover B).coordsC 0 ((cover B).resolutionC.e.hom m) (vertex (mk U g))

theorem values (m : Coeff B) {g h : G K} (e : Same U g h) : value B m g = value B m h := by
  apply constant _ _ e
  have h := (cover B).d_specC 0 ((cover B).resolutionC.e.hom m)
  exact h.symm.trans ((congrArg ((cover B).coordsC 1) (kerIncl_zero ((cover B).diffC 0) m)).trans
    (map_zero _))

theorem value_ext {m n : Coeff B} (h : ∀ g, value B m g = value B n g) : m = n := by
  apply (cover B).resolutionC.inj
  apply ((cover B).coordsC 0).injective
  funext σ
  let a : Simplex 0 := default
  obtain ⟨g,hg⟩ := (mk_open U).surjective (σ a)
  have eq : σ = vertex (mk U g) := by
    apply TopCat.ext
    intro b
    rw [Subsingleton.elim b a]
    exact hg.symm
  rw [eq]; exact h g

theorem exists_value (f : G K → ℂ) (h : ∀ g k, Same U g k → f g = f k) :
    ∃ m : Coeff B, ∀ g, value B m g = f g := by
  let q : X U → ℂ := Quot.lift f (by
    intro g k e; exact h g k (same_of_mk (Quot.sound e)))
  let a : Simplex 0 := default
  let c : ComplexCochains (cover B).X 0 := fun σ => q (σ a)
  have d : deltaC c = 0 := by
    funext s
    let x := SimplexCategory.toTop₀.map (SimplexCategory.δ (0 : Fin 2)) a
    let y := SimplexCategory.toTop₀.map (SimplexCategory.δ (1 : Fin 2)) a
    obtain ⟨g,hg⟩ := (mk_open U).surjective (s x)
    obtain ⟨k,hk⟩ := (mk_open U).surjective (s y)
    have e : q (s x) = q (s y) := by
      rw [← hg,← hk]
      exact h g k (same_on_simplex s x y hg.symm hk.symm)
    simp [deltaC,Fin.sum_univ_two]
    change q (s x) + -q (s y) = 0
    rw [e,add_neg_cancel]
  let v := ((cover B).coordsC 0).symm c
  have hv : ((cover B).diffC 0).hom v = 0 := by
    apply ((cover B).coordsC 1).injective
    rw [FreeCover.d_specC,map_zero,show (cover B).coordsC 0 v = c from
      LinearEquiv.apply_symm_apply _ _,d]
  obtain ⟨m,hm⟩ := ((cover B).resolutionC.ex0 v).mp hv
  refine ⟨m,fun g => ?_⟩
  rw [value,hm,show (cover B).coordsC 0 v = c from LinearEquiv.apply_symm_apply _ _]
  rfl

theorem value_action (m : Coeff B) (γ : RationalGroup K) (g : G K) :
    value B ((cover B).resolutionC.M.ρ γ m) g = value B m (diagonal γ⁻¹ * g) := by
  rw [value,Rep.hom_comm_apply]
  exact (cover B).actionC 0 γ ((cover B).resolutionC.e.hom m) (vertex (mk U g))

theorem value_pull (D : Good L) (g : Gf K) (a : Fits U L g) (m : Coeff B) (y : G K) :
    value D ((lift B D g a).morC.fM.hom m) y = value B m (y * (g,1)) := by
  unfold value
  exact (lift B D g a).pull_specC 0 ((cover B).resolutionC.e.hom m) (vertex (mk L y))
end JSP1038.Adelic.Components
