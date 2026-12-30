import JSP1038.FiniteSections

/-! The augmentation, exactness and translation maps for the level complex.
No level-dependent maps on cohomology are supplied as data. -/
noncomputable section
namespace JSP1038.Adelic.Sections
open CategoryTheory NumberField Components
open JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] {U L : Level K}
namespace ArchComplex
variable (A : ArchComplex K) (B : Good U)

theorem zero_ext {v w : sectionRep U (A.X 0)}
    (e : ∀ x y, A.ev (v.val x) y = A.ev (w.val x) y) : v = w :=
  Subtype.ext (funext fun x => A.inj (funext (e x)))

theorem exists_aug (m : Coeff B) : ∃ v : sectionRep U (A.X 0),
    (applyMap U (A.d 0)).hom v = 0 ∧ ∀ x y, A.ev (v.val x) y = value B m (x,y) := by
  have h (x : Gf K) := A.constants (fun y => value B m (x,y)) (fun y z e =>
    values B m (g := (x,y)) (h := (x,z)) ⟨by simp,e⟩)
  refine ⟨⟨fun x => (h x).choose,?_⟩,?_,?_⟩
  · intro x x' he
    apply A.inj
    rw [(h x).choose_spec.2,(h x').choose_spec.2]
    exact funext fun y => values B m ⟨he,fun _ => rfl⟩
  · exact Subtype.ext (funext fun x => (h x).choose_spec.1)
  · exact fun x y => congrFun (h x).choose_spec.2 y

def aug (m : Coeff B) := (A.exists_aug B m).choose

theorem aug_eval (m : Coeff B) (x y) :
    A.ev ((A.aug B m).val x) y = value B m (x,y) := (A.exists_aug B m).choose_spec.2 x y

theorem value_add (m n : Coeff B) (g : G K) :
    value B (m+n) g = value B m g + value B n g := by
  simp only [value,map_add]; rfl

theorem value_smul (r : ℂ) (m : Coeff B) (g : G K) :
    value B (r • m) g = r • value B m g := by
  simp only [value,map_smul]; rfl

def augmentation : (cover B).resolutionC.M ⟶ sectionRep U (A.X 0) :=
  Rep.ofHom ⟨{
    toFun := A.aug B
    map_add' := fun m n => A.zero_ext (fun x y => by
      change A.ev ((A.aug B (m+n)).val x) y =
        A.ev ((A.aug B m).val x + (A.aug B n).val x) y
      erw [map_add,Pi.add_apply,aug_eval,aug_eval,aug_eval,value_add])
    map_smul' := fun r m => A.zero_ext (fun x y => by
      change A.ev ((A.aug B (r • m)).val x) y = A.ev (r • (A.aug B m).val x) y
      erw [map_smul,Pi.smul_apply,aug_eval,aug_eval,value_smul])},
    fun γ => LinearMap.ext fun m => A.zero_ext (fun x y => by
      change A.ev ((A.aug B ((cover B).resolutionC.M.ρ γ m)).val x) y =
        A.ev ((A.X 0).ρ γ ((A.aug B m).val ((diagonal γ⁻¹).1 * x))) y
      erw [A.left,aug_eval,aug_eval,value_action]
      rfl)⟩

theorem aug_injective : Function.Injective (A.augmentation B).hom := by
  intro m n e
  apply value_ext B
  rintro ⟨x,y⟩
  rw [← A.aug_eval,← A.aug_eval B n]
  exact congrArg (fun v : sectionRep U (A.X 0) => A.ev (v.val x) y) e

theorem exact_zero (v : sectionRep U (A.X 0)) :
    (applyMap U (A.d 0)).hom v = 0 ↔ v ∈ Set.range (A.augmentation B).hom := by
  constructor
  · intro h
    have d (x : Gf K) : (A.d 0).hom (v.val x) = 0 :=
      congrFun (congrArg Subtype.val h) x
    obtain ⟨m,hm⟩ := exists_value B (fun g => A.ev (v.val g.1) g.2) (by
      intro g k e
      rw [v.property _ _ e.1]
      exact A.kernel _ (d _) _ _ e.2)
    refine ⟨m,A.zero_ext (fun x y => ?_)⟩
    exact (A.aug_eval B m x y).trans (hm (x,y))
  · rintro ⟨m,rfl⟩
    exact (A.exists_aug B m).choose_spec.1

/-- A locally finite partition on the cover acts on arbitrary families of
forms. Its sum need not be a chain map. -/
structure Average (U : Level K) (k : ℕ) where
  sum : (RationalGroup K → sectionRep U (A.X k)) →+ sectionRep U (A.X k)
  equiv : ∀ F γ, sum (fun δ => (sectionRep U (A.X k)).ρ γ (F (γ⁻¹ * δ))) =
    (sectionRep U (A.X k)).ρ γ (sum F)
  const : ∀ v, sum (fun _ => v) = v

def resolution (s : ∀ k, A.Average U k) : AcyclicResolution₂ ℂ (RationalGroup K) where
  M := (cover B).resolutionC.M
  X k := sectionRep U (A.X k)
  d k := applyMap U (A.d k)
  e := A.augmentation B
  sq k v := Subtype.ext (funext fun x => A.sq k (v.val x))
  inj := A.aug_injective B
  ex0 := A.exact_zero B
  ex k := exact_sections U _ _ (A.poincare k)
  ac k := JSP1038LocalDeRham.ContractionAcyclic.acyc_core _
    (s k).sum (s k).equiv (s k).const

variable (D : Good L)
def translate (s : ∀ k, A.Average U k) (t : ∀ k, A.Average L k)
    (g : Gf K) (a : Fits U L g) :
    AcyclicResolution₂.Mor (A.resolution B s) (A.resolution D t) where
  fM := (lift B D g a).morC.fM
  f k := pull (A.X k) g a
  comm _ _ := rfl
  comm_e m := by
    apply A.zero_ext
    intro x y
    change A.ev ((A.aug B m).val (x*g)) y =
      A.ev ((A.aug D ((lift B D g a).morC.fM.hom m)).val x) y
    erw [aug_eval,aug_eval,value_pull]
    simp

end ArchComplex
end JSP1038.Adelic.Sections
