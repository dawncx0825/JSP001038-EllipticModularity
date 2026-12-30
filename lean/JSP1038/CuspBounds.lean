import JSP1038.MetricLimit
import JSP1038.Partition
import JSP1038.HalfTwist

/-! Construct Descent from a coefficient model, a local integral formula,
and quantitative cusp bounds. This does not assert existence of the model. -/
noncomputable section
namespace JSP1038.Adelic
open Sections Sections.ArchComplex Cartan Filter MeasureTheory FiniteTensor
open scoped Topology TensorProduct
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [NumberField K]
  {A : ArchComplex K} {n : ℕ} {U : Level K}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Gf K) V}

structure Bounds (U : Level K) (o : Origin A π n) where
  T : A.Truncation U
  w : Cutoff U
  coordinates : ∀ k, ArchComplex.Coefficients A U k w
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
  equiv : ∀ x, frame.Basic (tensor x)
  character : ∀ x, frame.omega (tensor x) = 0
  eval : Cartan.F I M →ₗ[ℂ] A.Total U
  identity : ∀ x, eval (tensor x) = o.form U x
  diff : ∀ x, A.diff U (eval (tensor x)) = eval (frame.d (tensor x))
  starDiff : ∀ x, A.diff U (eval (complement (tensor x))) = eval (frame.d (complement (tensor x)))
  conjugate : A.Total U →+ A.Total U
  realDiff : ∀ y, A.diff U (conjugate y) = conjugate (A.diff U y)
  trace : ∀ x, T.slab.TraceBounds (conjugate (eval (complement (tensor x))))
  boundary : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ v,
    ‖T.slab.flux t (o.form U x) v‖ ≤ C * Real.exp (-t) * ‖v‖
  H : MeasureModel M
  scale : ℂ
  nonzero : scale ≠ 0
  wedge : ∀ x, ∀ᶠ t in atTop,
    T.integral t (o.form U x) (conjugate (eval (complement (tensor x)))) =
      scale * ∫ z in H.trunc t, H.wedge (tensor x) (complement (tensor x)) z ∂H.μ

attribute [instance] Bounds.finI Bounds.ord Bounds.finJ Bounds.groupM Bounds.innerM

namespace Bounds
variable {o : Origin A π n} (P : Bounds U o)
  (h : ∀ v, (∀ g, o.ev (π g v) = 0) → v = 0)

include h in
theorem faithful : Function.Injective P.tensor := by
  intro x y e
  exact o.faithful U h ((P.identity x).symm.trans
    ((congrArg P.eval e).trans (P.identity y)))

def charts : A.Charts U := of_cutoff P.T P.w P.coordinates

def descend (B : Good U) : Descent (P.charts.forms B) π n where
  finite := P.finite
  I := P.I
  J := P.J
  M := P.M
  frame := P.frame
  tensor := P.tensor
  faithful := P.faithful h
  equiv := P.equiv
  character := P.character
  eval := P.eval
  graded x := P.identity x ▸ o.degree U x
  diff := P.diff
  starDiff := P.starDiff
  conjugate := P.conjugate
  realDiff := P.realDiff
  ends x := (P.trace x).ends
  rapid x := by
    have e := P.boundary x
    rw [← P.identity x] at e
    exact Slab.flux_decay (S := P.T.slab) _ e
  scale := P.scale
  nonzero := P.nonzero
  metric x := by
    refine (P.H.limit (P.tensor x) P.scale).congr' ?_
    filter_upwards [P.wedge x] with t e
    rw [← P.identity x] at e
    exact e.symm

def localForm (B : Good U) : LocalForm U B o :=
  ⟨P.charts,P.descend h B,P.identity⟩
end Bounds

variable {Y : Place K → Type} [∀ w, AddCommGroup (Y w)] [∀ w, Module ℂ (Y w)]
variable (F : Factors Y)
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] (Flath.restricted F.ref : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem of_bounds
    (o : Origin A ((Tangent.arch K).action F.twisted.action) (bottomDegree K))
    (faith : ∀ v, (∀ g, o.ev (((Tangent.arch K).action F.twisted.action) g v) = 0) → v = 0)
    (P : ∀ L, (actualTower (maximal K)).good L → Bounds L o) :
    Embeds (Copies F.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds F.twisted.action (totalAction K) :=
  F.of_twisted_forms o (fun L h => (P L h).localForm faith (baseGood (maximal K) L h))

end JSP1038.Adelic
