import JSP1038.SectionResolution

/-! Forms on the quotient as invariant families. The differential acts
at infinity and the pullback changes only the finite coordinate. -/
noncomputable section
namespace JSP1038.Adelic.Sections.ArchComplex
open CategoryTheory
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K]
variable (A : ArchComplex K) (U : Level K)

abbrev inv (k : ℕ) := (sectionRep U (A.X k)).ρ.invariants
abbrev Total := (k : ℕ) → A.inv U k

def fixedMap {M N : Mod K} (f : M ⟶ N) : M.ρ.invariants →ₗ[ℂ] N.ρ.invariants where
  toFun v := ⟨f.hom v.val, fun γ => (Rep.hom_comm_apply f γ v.val).symm.trans
    (congrArg f.hom (v.property γ))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def delta (k : ℕ) : A.inv U k →ₗ[ℂ] A.inv U (k+1) :=
  fixedMap (applyMap U (A.d k))

theorem square (k : ℕ) (x : A.inv U k) : A.delta U _ (A.delta U k x) = 0 :=
  Subtype.ext (Subtype.ext (funext fun y => A.sq k (x.val.val y)))

def diff : Module.End ℂ (A.Total U) where
  toFun v
    | 0 => 0
    | k+1 => A.delta U k (v k)
  map_add' v w := by funext k; cases k <;> simp
  map_smul' r v := by funext k; cases k <;> simp

theorem dd (v : A.Total U) : A.diff U (A.diff U v) = 0 := by
  funext k
  rcases k with _|(_|k)
  · rfl
  · exact map_zero (A.delta U 0)
  · exact A.square U k (v k)

def degree (k : ℕ) : Submodule ℂ (A.Total U) where
  carrier := {v | ∀ j, j ≠ k → v j = 0}
  zero_mem' _ _ := rfl
  add_mem' a b j h := by rw [Pi.add_apply,a j h,b j h,add_zero]
  smul_mem' r _ a j h := by rw [Pi.smul_apply,a j h,smul_zero]

theorem raises (k : ℕ) (x : A.degree U k) : A.diff U x.val ∈ A.degree U (k+1) := by
  intro j h
  cases j with
  | zero => rfl
  | succ j =>
    change A.delta U j (x.val j) = 0
    rw [x.property j (by omega),map_zero]

def up (k : ℕ) : A.degree U k →ₗ[ℂ] (sectionRep U (A.X k) : Type) where
  toFun x := (x.val k).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem faithful (k : ℕ) : Function.Injective (A.up U k) := by
  intro x y e
  apply Subtype.ext
  funext j
  by_cases h : j = k
  · subst j; exact Subtype.ext e
  · rw [x.property j h,y.property j h]

theorem fixed (k : ℕ) (v : sectionRep U (A.X k)) :
    (∀ γ, (sectionRep U (A.X k)).ρ γ v = v) ↔ v ∈ Set.range (A.up U k) := by
  constructor
  · intro hv
    let w : A.inv U k := ⟨v,hv⟩
    refine ⟨⟨Pi.single k w,fun j h => Pi.single_eq_of_ne h _⟩,?_⟩
    change ((Pi.single k w : A.Total U) k).val = w.val
    rw [Pi.single_eq_same]
  · rintro ⟨x,rfl⟩
    exact (x.val k).property

variable {U} {L : Level K}
def shift (g : Gf K) (a : Fits U L g) : A.Total U →ₗ[ℂ] A.Total L where
  toFun v k := fixedMap (pull (A.X k) g a) (v k)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r v := funext fun k => map_smul (fixedMap (pull (A.X k) g a)) r (v k)

theorem commute (g : Gf K) (a : Fits U L g) (v : A.Total U) :
    A.diff L (A.shift g a v) = A.shift g a (A.diff U v) := by
  funext k
  cases k <;> rfl

theorem graded (g : Gf K) (a : Fits U L g) {k : ℕ} (v : A.Total U)
    (h : v ∈ A.degree U k) : A.shift g a v ∈ A.degree L k := by
  intro j e
  change fixedMap (pull (A.X j) g a) (v j) = 0
  rw [h j e,map_zero]

def evaluate (k : ℕ) (v : A.Total U) (y : Gf K) : A.X k := (v k).val.val y

theorem evaluate_shift (g : Gf K) (a : Fits U L g) (v : A.Total U) (y : Gf K) (k : ℕ) :
    A.evaluate k (A.shift g a v) y = A.evaluate k v (y*g) := rfl

theorem eval_inj {k : ℕ} {v w : A.Total U} (hv : v ∈ A.degree U k)
    (hw : w ∈ A.degree U k) (e : ∀ y, A.evaluate k v y = A.evaluate k w y) : v = w :=
  congrArg Subtype.val (A.faithful U k (a₁ := ⟨v,hv⟩) (a₂ := ⟨w,hw⟩)
    (Subtype.ext (funext e)))
end JSP1038.Adelic.Sections.ArchComplex
