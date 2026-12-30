import JSP1038.SectionPull

/-! The finite arguments of a global automorphic form. Pullbacks for all
pairs of levels follow from a single evaluation at the finite identity. -/
noncomputable section
namespace JSP1038.Adelic
open Sections Sections.ArchComplex
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : ArchComplex K} {n : ℕ} {π : Representation ℂ (Gf K) V}

structure Origin (A : ArchComplex K) (π : Representation ℂ (Gf K) V) (n : ℕ) where
  ev : V →ₗ[ℂ] (A.X n : Type)
  rational : ∀ γ v, ev (π (diagonal γ).1 v) = (A.X n).ρ γ (ev v)

namespace Origin
variable (o : Origin A π n) (U : Level K)

def family (x : invariants π U) : sectionRep U (A.X n) :=
  ⟨fun y => o.ev (π y x.val),by
    intro y z e
    have h := congrArg (π y) (x.property _ e)
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at h
    exact congrArg o.ev h.symm⟩

theorem invariant (x : invariants π U) (γ : RationalGroup K) :
    (sectionRep U (A.X n)).ρ γ (o.family U x) = o.family U x := by
  apply Subtype.ext
  funext y
  change (A.X n).ρ γ (o.ev (π ((diagonal γ⁻¹).1 * y) x.val)) = o.ev (π y x.val)
  rw [← o.rational,← Module.End.mul_apply,← map_mul,← mul_assoc,← Prod.fst_mul,
    ← diag_mul,mul_inv_cancel,diag_one,Prod.fst_one,one_mul]

def atLevel : invariants π U →ₗ[ℂ] A.inv U n where
  toFun x := ⟨o.family U x,o.invariant U x⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact (congrArg o.ev (map_add (π z) x.val y.val)).trans (map_add _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact (congrArg o.ev (map_smul (π z) c x.val)).trans (map_smul _ _ _)

def form : invariants π U →ₗ[ℂ] A.Total U :=
  (LinearMap.single ℂ (fun j => (A.inv U j : Type)) n).comp (o.atLevel U)

theorem degree (x : invariants π U) : o.form U x ∈ A.degree U n := by
  intro j h
  exact Pi.single_eq_of_ne h _

theorem eval (x : invariants π U) (y : Gf K) :
    A.evaluate n (o.form U x) y = o.ev (π y x.val) := by
  change ((Pi.single n (o.atLevel U x) : A.Total U) n).val.val y = _
  rw [Pi.single_eq_same]
  rfl

theorem translate {L : Level K} (g : Gf K) (a : Fits U L g) (x : invariants π U) :
    A.shift g a (o.form U x) = o.form L (shiftVector g a x) := by
  apply A.eval_inj (A.graded g a _ (o.degree U x)) (o.degree L _)
  intro y
  rw [A.evaluate_shift,eval,eval,map_mul]
  rfl

theorem faithful (h : ∀ v, (∀ g, o.ev (π g v) = 0) → v = 0) :
    Function.Injective (o.form U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  apply Subtype.ext
  apply h
  intro g
  rw [← o.eval U x g,e]
  rfl
end Origin

def baseGood (U : Level K) (L : Level K) (h : (actualTower U).good L) : Good L :=
  (domain U (fun T _ => cones T)).base.geometry.good h

/-- Local analytic data at each level. There is no translation field. -/
structure LocalForm (U : Level K) (B : Good U) (o : Origin A π n) where
  charts : A.Charts U
  data : Descent (charts.forms B) π n
  atLevel : ∀ x, data.eval (data.tensor x) = o.form U x

theorem LocalForm.realizes {U : Level K} {B : Good U} {o : Origin A π n}
    (P : LocalForm U B o) : Charts.Realizes P.data o.ev := by
  intro x y
  exact (congrArg (fun v : A.Total U => A.evaluate n v y) (P.atLevel x)).trans (o.eval U x y)

def paperData (U : Level K) (o : Origin A π n)
    (P : ∀ L h, LocalForm L (baseGood U L h) o) : PaperData (actualTower U) π n where
  forms L h := (P L h).charts.forms (baseGood U L h)
  descent L h := (P L h).data
  translations L M h k g a := Charts.translation (P L h).data (P M k).data o.ev
    (P L h).realizes (P M k).realizes g a

open scoped TensorProduct
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem of_local_forms (U : Level K) (π : Representation ℂ (Gf K) V)
    (s : ∀ x, ∃ L, x ∈ invariants π L)
    (o : Origin A ((Tangent.arch K).action π) (bottomDegree K))
    (P : ∀ L h, LocalForm L (baseGood U L h) o) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  of_paper U π s (paperData U o P)
end JSP1038.Adelic
