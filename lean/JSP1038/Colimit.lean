import JSP1038.Singular

/-! The degreewise direct limit and its action by all finite adelic translations.
No neatness, injectivity of transition maps or nonemptiness of the index is assumed. -/
noncomputable section
namespace JSP1038
open Module
open scoped Classical
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K] {U V L : Level K} {n : ℕ}

theorem refine_two (U V : Level K) : ∃ L : Level K, L.val ≤ U.val ∧ L.val ≤ V.val :=
  ⟨⟨U.val ⊓ V.val, U.property.1.inter V.property.1,
    U.property.2.inter_right (V.val.isClosed_of_isOpen V.property.1)⟩, inf_le_left, inf_le_right⟩

theorem Fits.restrict {g : Gf K} (a : Fits U V g) (h : L.val ≤ V.val) :
    Fits U L g := fun u hu => a u (h hu)

theorem Fits.mul {g h : Gf K} (a : Fits V L g) (b : Fits U V h) : Fits U L (g*h) := by
  intro u hu
  simpa only [mul_inv_rev, mul_assoc] using b _ (a u hu)

theorem changeLevel_mul {g h k : Gf K} (a : Fits V L g) (b : Fits U V h)
    (c : Fits U L k) (e : g*h = k) (x : HC U n) :
    changeLevel n g a (changeLevel n h b x) = changeLevel n k c x := by
  subst k
  exact changeLevel_comp _ _ _ _ _ _

abbrev Ix (K : Type) [Field K] [NumberField K] := (Level K)ᵒᵈ
abbrev stage (K : Type) [Field K] [NumberField K] (n : ℕ) (i : Ix K) :=
  HC (OrderDual.ofDual i) n

def transition (K : Type) [Field K] [NumberField K] (n : ℕ)
    (i j : Ix K) (h : i ≤ j) : stage K n i →ₗ[ℂ] stage K n j :=
  changeLevel n 1 (fits_one h)

instance levelsDirected : IsDirectedOrder (Ix K) :=
  ⟨fun i j => refine_two (OrderDual.ofDual i) (OrderDual.ofDual j)⟩

instance transitionSystem : DirectedSystem (stage K n) (transition K n · · ·) where
  map_self := fun _ x => changeLevel_id x
  map_map := fun _ _ _ _ _ x => changeLevel_mul _ _ _ (one_mul _) x

abbrev Degree (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  Module.DirectLimit (stage K n) (transition K n)

def includeAt (U : Level K) (n : ℕ) : HC U n →ₗ[ℂ] Degree K n :=
  Module.DirectLimit.of ℂ (Ix K) (stage K n) (transition K n) (OrderDual.toDual U)

theorem include_refine (h : V.val ≤ U.val) (x : HC U n) :
    includeAt V n (changeLevel n 1 (fits_one h) x) = includeAt U n x :=
  Module.DirectLimit.of_f (f := transition K n) (i := OrderDual.toDual U)
    (j := OrderDual.toDual V) (hij := h) (x := x)

theorem include_zero_iff (x : HC U n) :
    includeAt U n x = 0 ↔ ∃ V : Level K, ∃ h : V.val ≤ U.val,
      changeLevel n 1 (fits_one h) x = 0 := by
  constructor
  · intro h
    exact Module.DirectLimit.of.zero_exact (f := transition K n) (i := OrderDual.toDual U) h
  · rintro ⟨V,h,e⟩
    rw [← include_refine h x, e, map_zero]

theorem include_translate_eq (g : Gf K) (a : Fits U V g) (b : Fits U L g) (x : HC U n) :
    includeAt V n (changeLevel n g a x) = includeAt L n (changeLevel n g b x) := by
  obtain ⟨W,hV,hL⟩ := refine_two V L
  rw [← include_refine hV, ← include_refine hL,
    changeLevel_mul _ _ (a.restrict hV) (one_mul _),
    changeLevel_mul _ _ (a.restrict hV) (one_mul _)]

theorem fits_exists (U : Level K) (g : Gf K) : ∃ V : Level K, Fits U V g := by
  obtain ⟨V,_,h⟩ := common_level U {g}
  exact ⟨V,h g (Finset.mem_singleton_self _)⟩

def sendAt (n : ℕ) (g : Gf K) (U : Level K) : HC U n →ₗ[ℂ] Degree K n :=
  (includeAt (fits_exists U g).choose n).comp (changeLevel n g (fits_exists U g).choose_spec)

theorem sendAt_eq (g : Gf K) (a : Fits U V g) (x : HC U n) :
    sendAt n g U x = includeAt V n (changeLevel n g a x) :=
  include_translate_eq g _ _ _

def actDegree (n : ℕ) (g : Gf K) : Degree K n →ₗ[ℂ] Degree K n :=
  Module.DirectLimit.lift ℂ (Ix K) (stage K n) (transition K n)
    (fun i => sendAt n g (OrderDual.ofDual i)) (by
      intro i j h x
      obtain ⟨L,a⟩ := fits_exists (OrderDual.ofDual j) g
      have b : Fits (OrderDual.ofDual i) L g := fun u hu => h (a u hu)
      rw [sendAt_eq g a,sendAt_eq g b]
      exact congrArg (includeAt L n) (changeLevel_mul a (fits_one h) b (mul_one g) x))

theorem actDegree_at (g : Gf K) (a : Fits U V g) (x : HC U n) :
    actDegree n g (includeAt U n x) = includeAt V n (changeLevel n g a x) := by
  unfold actDegree includeAt
  erw [Module.DirectLimit.lift_of]
  exact sendAt_eq g a x

def degreeAction (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Representation ℂ (Gf K) (Degree K n) where
  toFun := actDegree n
  map_one' := by
    apply Module.DirectLimit.hom_ext
    intro i
    apply LinearMap.ext
    intro x
    let U := OrderDual.ofDual i
    change actDegree n 1 (includeAt U n x) = includeAt U n x
    rw [actDegree_at _ (fits_one (le_refl U.val)),changeLevel_id]
  map_mul' g h := by
    apply Module.DirectLimit.hom_ext
    intro i
    apply LinearMap.ext
    intro x
    let U := OrderDual.ofDual i
    obtain ⟨V,b⟩ := fits_exists U h
    obtain ⟨L,a⟩ := fits_exists V g
    change actDegree n (g*h) (includeAt U n x) =
      actDegree n g (actDegree n h (includeAt U n x))
    rw [actDegree_at h b, actDegree_at g a, actDegree_at _ (a.mul b),
      changeLevel_comp _ _ a b (a.mul b)]
end JSP1038
