import JSP1038.FlathAssembly

/-! Separating the finite and infinite places in an algebraic restricted tensor product. -/
noncomputable section
namespace JSP1038.Split
open PiTensorProduct Function Filter
open scoped TensorProduct Classical
set_option maxHeartbeats 3200000
variable {I J : Type} (V : I ⊕ J → Type)
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

abbrev L (i : I) := V (.inl i)
abbrev R (j : J) := V (.inr j)
abbrev A := ⨂[ℂ] i, L V i
abbrev B := ⨂[ℂ] j, R V j
abbrev C := ⨂[ℂ] i, V i

def pair (x : ∀ i, L V i) (y : ∀ j, R V j) : ∀ p, V p := Sum.rec x y

omit [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V i)] in
theorem left [DecidableEq I] [DecidableEq (I ⊕ J)]
    (x : ∀ i, L V i) (y : ∀ j, R V j) (i : I) (a : L V i) :
    pair V (update x i a) y = update (pair V x y) (.inl i) a := by
  funext p
  cases p with
  | inl k =>
    by_cases h : k = i
    · subst k; simp [pair]
    · simp [pair,h]
  | inr k => simp [pair]

omit [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V i)] in
theorem right [DecidableEq J] [DecidableEq (I ⊕ J)]
    (x : ∀ i, L V i) (y : ∀ j, R V j) (j : J) (b : R V j) :
    pair V x (update y j b) = update (pair V x y) (.inr j) b := by
  funext p
  cases p with
  | inr k =>
    by_cases h : k = j
    · subst k; simp [pair]
    · simp [pair,h]
  | inl k => simp [pair]

def insert (y : ∀ j, R V j) : A V →ₗ[ℂ] C V := lift
  { toFun := fun x => tprod ℂ (pair V x y)
    map_update_add' := by intros; simp only [left,MultilinearMap.map_update_add]
    map_update_smul' := by intros; simp only [left,MultilinearMap.map_update_smul] }

theorem insert_pure (x : ∀ i, L V i) (y : ∀ j, R V j) :
    insert V y (tprod ℂ x) = tprod ℂ (pair V x y) := lift.tprod _

def combine : B V ⊗[ℂ] A V →ₗ[ℂ] C V := TensorProduct.lift (lift
  { toFun := insert V
    map_update_add' := by
      intros
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      simp only [LinearMap.compMultilinearMap_apply,LinearMap.add_apply,insert_pure,
        right,MultilinearMap.map_update_add]
    map_update_smul' := by
      intros
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      simp only [LinearMap.compMultilinearMap_apply,LinearMap.smul_apply,insert_pure,
        right,MultilinearMap.map_update_smul] })

theorem combine_pure (x : ∀ i, L V i) (y : ∀ j, R V j) :
    combine V (tprod ℂ y ⊗ₜ[ℂ] tprod ℂ x) = tprod ℂ (pair V x y) := by
  rw [combine,TensorProduct.lift.tmul,lift.tprod]
  exact insert_pure V x y

def fst (z : ∀ p, V p) (i : I) : L V i := z (.inl i)
def snd (z : ∀ p, V p) (j : J) : R V j := z (.inr j)

omit [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V i)] in
theorem updateL [DecidableEq (I ⊕ J)] (z : ∀ p, V p) (i : I) (a : L V i) :
    update z (.inl i) a = pair V (update (fst V z) i a) (snd V z) := by
  rw [left]
  have h : pair V (fst V z) (snd V z) = z := by funext p; cases p <;> rfl
  rw [h]

omit [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V i)] in
theorem updateR [DecidableEq (I ⊕ J)] (z : ∀ p, V p) (j : J) (b : R V j) :
    update z (.inr j) b = pair V (fst V z) (update (snd V z) j b) := by
  rw [right]
  have h : pair V (fst V z) (snd V z) = z := by funext p; cases p <;> rfl
  rw [h]

omit [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V i)] in
@[simp] theorem fst_pair (x : ∀ i, L V i) (y : ∀ j, R V j) :
    fst V (pair V x y) = x := rfl
omit [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V i)] in
@[simp] theorem snd_pair (x : ∀ i, L V i) (y : ∀ j, R V j) :
    snd V (pair V x y) = y := rfl

def separate : C V →ₗ[ℂ] B V ⊗[ℂ] A V := lift
  { toFun := fun z => tprod ℂ (snd V z) ⊗ₜ[ℂ] tprod ℂ (fst V z)
    map_update_add' := by
      intro _ z p
      cases p <;> intros <;> simp only [updateL,updateR,fst_pair,snd_pair,
        MultilinearMap.map_update_add,TensorProduct.add_tmul,TensorProduct.tmul_add]
    map_update_smul' := by
      intro _ z p
      cases p <;> intros <;> simp only [updateL,updateR,fst_pair,snd_pair,
        MultilinearMap.map_update_smul,TensorProduct.smul_tmul',TensorProduct.tmul_smul] }

theorem recover : (separate V).comp (combine V) = LinearMap.id := by
  apply TensorProduct.ext'
  intro y x
  induction y using PiTensorProduct.induction_on with
  | add a b ha hb => rw [TensorProduct.add_tmul,map_add,map_add,ha,hb]
  | smul_tprod c y =>
    rw [← TensorProduct.smul_tmul',map_smul,map_smul]
    congr 1
    induction x using PiTensorProduct.induction_on with
    | add a b ha hb => rw [TensorProduct.tmul_add,map_add,map_add,ha,hb]
    | smul_tprod d x =>
      rw [TensorProduct.tmul_smul,map_smul,map_smul,LinearMap.comp_apply,combine_pure,
        separate,lift.tprod]
      rfl

variable (e : ∀ p, V p)
abbrev D := Flath.restricted (fst V e)

def join : B V ⊗[ℂ] (D V e : Type) →ₗ[ℂ] C V :=
  (combine V).comp (TensorProduct.map LinearMap.id (D V e).subtype)

theorem join_apply (y : B V) (x : D V e) :
    join V e (y ⊗ₜ[ℂ] x) = combine V (y ⊗ₜ[ℂ] x.val) := by
  rw [join,LinearMap.comp_apply,TensorProduct.map_tmul]; rfl

theorem injective : Injective (join V e) := by
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (D V e).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have h : (TensorProduct.map (LinearMap.id : B V →ₗ[ℂ] B V) q).comp
      ((separate V).comp (join V e)) = LinearMap.id := by
    rw [join,← LinearMap.comp_assoc _ (combine V) (separate V),recover,LinearMap.id_comp]
    apply TensorProduct.ext'
    intro y x
    rw [LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
      ← LinearMap.comp_apply q (D V e).subtype,hq]
    rfl
  intro u v huv
  have a := LinearMap.congr_fun h u
  have b := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply,LinearMap.id_apply] at a b
  exact a.symm.trans ((congrArg _ (congrArg _ huv)).trans b)

omit [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V i)] in
theorem tail [Finite J] (x : ∀ i, L V i) (y : ∀ j, R V j)
    (hx : ∀ᶠ i in cofinite, x i = fst V e i) :
    ∀ᶠ p in cofinite, pair V x y p = e p := by
  apply eventually_cofinite.mpr
  apply (((eventually_cofinite.mp hx).image (@Sum.inl I J)).union
    (Set.finite_range (@Sum.inr I J))).subset
  rintro (i|j) h
  · exact Or.inl ⟨i,h,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

theorem mem [Finite J] (u : B V ⊗[ℂ] (D V e : Type)) :
    join V e u ∈ Flath.restricted e := by
  let S := Flath.restricted e
  induction u using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add]; exact S.add_mem a b
  | tmul y x =>
    rw [join_apply]
    induction y using PiTensorProduct.induction_on with
    | add _ _ a b => rw [TensorProduct.add_tmul,map_add]; exact S.add_mem a b
    | smul_tprod c y =>
      rw [← TensorProduct.smul_tmul',map_smul]
      apply S.smul_mem
      obtain ⟨x,hx⟩ := x
      change combine V (tprod ℂ y ⊗ₜ[ℂ] x) ∈ S
      induction hx using Submodule.span_induction with
      | mem t h =>
        obtain ⟨z,hz,rfl⟩ := h
        rw [combine_pure]
        exact Submodule.subset_span ⟨_,tail V e z y hz,rfl⟩
      | zero => rw [TensorProduct.tmul_zero,map_zero]; exact S.zero_mem
      | add _ _ _ _ a b => rw [TensorProduct.tmul_add,map_add]; exact S.add_mem a b
      | smul _ _ _ a => rw [TensorProduct.tmul_smul,map_smul]; exact S.smul_mem _ a

theorem onto (t : C V) (ht : t ∈ Flath.restricted e) :
    t ∈ LinearMap.range (join V e) := by
  induction ht using Submodule.span_induction with
  | mem u h =>
    obtain ⟨z,hz,rfl⟩ := h
    have hx : ∀ᶠ i in cofinite, fst V z i = fst V e i :=
      eventually_cofinite.mpr ((eventually_cofinite.mp hz).preimage
        (Set.injOn_of_injective Sum.inl_injective))
    let x : D V e := ⟨tprod ℂ (fst V z), Submodule.subset_span ⟨_,hx,rfl⟩⟩
    refine ⟨tprod ℂ (snd V z) ⊗ₜ[ℂ] x,?_⟩
    rw [join_apply]
    change combine V (tprod ℂ (snd V z) ⊗ₜ[ℂ] tprod ℂ (fst V z)) = _
    rw [combine_pure]
    congr 1
    funext p
    cases p <;> rfl
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ a b => exact Submodule.add_mem _ a b
  | smul _ _ _ a => exact Submodule.smul_mem _ _ a

theorem ext {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (f g : B V ⊗[ℂ] (D V e : Type) →ₗ[ℂ] Z)
    (h : ∀ (y : ∀ j, R V j) (x : ∀ i, L V i) (hx : ∀ᶠ i in cofinite, x i = fst V e i),
      let v : D V e := ⟨tprod ℂ x,Submodule.subset_span ⟨x,hx,rfl⟩⟩
      f (tprod ℂ y ⊗ₜ[ℂ] v) = g (tprod ℂ y ⊗ₜ[ℂ] v)) : f = g := by
  apply TensorProduct.ext'
  intro y x
  induction y using PiTensorProduct.induction_on with
  | add _ _ a b => rw [TensorProduct.add_tmul,map_add,map_add,a,b]
  | smul_tprod c y =>
    rw [← TensorProduct.smul_tmul',map_smul,map_smul]
    congr 1
    obtain ⟨x,hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨z,hz,rfl⟩ := ht
      exact h y z hz
    | zero =>
      change f (tprod ℂ y ⊗ₜ[ℂ] (0 : D V e)) = g (tprod ℂ y ⊗ₜ[ℂ] (0 : D V e))
      rw [TensorProduct.tmul_zero,map_zero,map_zero]
    | add x z hx hz a b =>
      let u : D V e := ⟨x,hx⟩
      let v : D V e := ⟨z,hz⟩
      change f (tprod ℂ y ⊗ₜ[ℂ] (u+v)) = g (tprod ℂ y ⊗ₜ[ℂ] (u+v))
      rw [TensorProduct.tmul_add,map_add,map_add]
      exact congrArg₂ (· + ·) a b
    | smul d x hx a =>
      let u : D V e := ⟨x,hx⟩
      change f (tprod ℂ y ⊗ₜ[ℂ] (d • u)) = g (tprod ℂ y ⊗ₜ[ℂ] (d • u))
      rw [TensorProduct.tmul_smul,map_smul,map_smul]
      exact congrArg (d • ·) a

end JSP1038.Split
#print axioms JSP1038.Split.injective
#print axioms JSP1038.Split.mem
#print axioms JSP1038.Split.onto
#print axioms JSP1038.Split.ext
