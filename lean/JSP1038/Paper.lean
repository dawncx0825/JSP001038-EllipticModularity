import JSP1038.Bottom
import JSP1038.DeRham

/-! Endpoint of §§11–12. Inputs concern the action before taking cohomology,
the geometry upstairs, the metric, and estimates on the ends. -/
noncomputable section
namespace JSP1038
open Cartan Filter
open scoped TensorProduct Topology
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] {U L : Level K} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Gf K) V}
  {C : FreeCover (RationalGroup K) U} {D : FreeCover (RationalGroup K) L}

structure Descent (A : FormResolution C) (π : Representation ℂ (Gf K) V) (n : ℕ) where
  finite : FiniteDimensional ℚ (Period.H U n)
  I : Type
  J : Type
  M : Type
  [finI : Fintype I]
  [ord : LinearOrder I]
  [finJ : Fintype J]
  [groupM : NormedAddCommGroup M]
  [innerM : InnerProductSpace ℂ M]
  frame : Frame I J M
  tensor : invariants π U →ₗ[ℂ] Cartan.F I M
  faithful : Function.Injective tensor
  equiv : ∀ x, frame.Basic (tensor x)
  character : ∀ x, frame.omega (tensor x) = 0
  eval : Cartan.F I M →ₗ[ℂ] A.S.W
  graded : ∀ x, eval (tensor x) ∈ A.degree n
  diff : ∀ x, A.S.d (eval (tensor x)) = eval (frame.d (tensor x))
  starDiff : ∀ x, A.S.d (eval (complement (tensor x))) =
    eval (frame.d (complement (tensor x)))
  conjugate : A.S.W →+ A.S.W
  realDiff : ∀ y, A.S.d (conjugate y) = conjugate (A.S.d y)
  ends : ∀ x, A.S.EndData (conjugate (eval (complement (tensor x))))
  rapid : ∀ x, Tendsto (fun t => A.S.flux t (eval (tensor x))) atTop (𝓝 0)
  scale : ℂ
  nonzero : scale ≠ 0
  metric : ∀ x, Tendsto (fun t => A.S.integral t (eval (tensor x))
    (conjugate (eval (complement (tensor x))))) atTop
    (𝓝 (scale * Frame.pair (tensor x) (tensor x)))

attribute [instance] Descent.finI Descent.ord Descent.finJ Descent.groupM Descent.innerM

namespace Descent
variable {A : FormResolution C} {B : FormResolution D}

def level (d : Descent A π n) : CuspLevel U π n where
  Y := @FormResolution.level _ _ _ _ _ _ _ A n d.finite
  I := d.I
  J := d.J
  M := d.M
  finI := d.finI
  ord := d.ord
  finJ := d.finJ
  groupM := d.groupM
  innerM := d.innerM
  frame := d.frame
  tensor := d.tensor
  faithful := d.faithful
  equiv := d.equiv
  character := d.character
  form := d.eval.comp d.tensor
  graded := d.graded
  dual x := d.conjugate (d.eval (Cartan.complement (d.tensor x)))
  differential x h := (d.diff x).trans ((congrArg d.eval h).trans (map_zero _))
  hodge x h := (d.realDiff _).trans ((congrArg d.conjugate
    ((d.starDiff x).trans ((congrArg d.eval h).trans (map_zero _)))).trans (map_zero _))
  ends := d.ends
  rapid := d.rapid
  scale := d.scale
  nonzero := d.nonzero
  metric := d.metric

structure Translation (d : Descent A π n) (e : Descent B π n) (g : Gf K)
    (a : Fits U L g) (f : C.Lift D (rightMap g a)) where
  pull : A.Pull B f n
  evaluation : ∀ x, (pull.map (d.level.closedForm x)).val =
    e.eval (e.tensor (shiftVector g a x))

def translated {d : Descent A π n} {e : Descent B π n} {g : Gf K} {a : Fits U L g}
    {f : C.Lift D (rightMap g a)} (P : Translation d e g a f) :
    d.level.Pull e.level g a where
  map := P.pull.map
  descend x := Subtype.ext (P.evaluation x)
  periods := FormResolution.natural P.pull
end Descent

structure PaperData (T : FreeTower K) (π : Representation ℂ (Gf K) V) (n : ℕ) where
  forms : ∀ U h, FormResolution (T.cover U h)
  descent : ∀ U h, Descent (forms U h) π n
  translations : ∀ U L hu hl g (a : Fits U L g),
    Descent.Translation (descent U hu) (descent L hl) g a (T.lift U L hu hl g a)

def PaperData.cusp {T : FreeTower K} (P : PaperData T π n)
    (s : ∀ x, ∃ U, x ∈ invariants π U) : CuspTower π n where
  good := T.good
  cofinal := T.cofinal
  smooth := s
  level U h := (P.descent U h).level
  pull U L hu hl g a := Descent.translated (P.translations U L hu hl g a)

namespace Arch
variable (A : Arch K)
local instance : AddCommGroup (A.W ⊗[ℂ] V) := Module.addCommMonoidToAddCommGroup ℂ

theorem smooth (s : ∀ x, ∃ U, x ∈ invariants π U) (x : A.W ⊗[ℂ] V) :
    ∃ U, x ∈ invariants (A.action π) U := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨U,hu⟩ := hx
    obtain ⟨L,hl⟩ := hy
    obtain ⟨P,a,b⟩ := refine_two U L
    exact ⟨P,fun g hg => by rw [map_add,hu g (a hg),hl g (b hg)]⟩
  | tmul w x =>
    obtain ⟨U,hu⟩ := s x
    refine ⟨U,fun g hg => ?_⟩
    unfold action
    rw [Representation.tprod_apply,TensorProduct.map_tmul,hu g hg]
    rfl

theorem paper (π : Representation ℂ (Gf K) V) (s : ∀ x, ∃ U, x ∈ invariants π U)
    (T : FreeTower K) (P : PaperData T (A.action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  A.bottom_of_cusp π (P.cusp (A.smooth s))
end Arch
end JSP1038
