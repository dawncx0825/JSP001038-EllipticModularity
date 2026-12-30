import JSP1038.Hodge
import JSP1038.Periods
import JSP1038.Stokes

/-! Sections 11–12. No injectivity of the map from cusp forms to
cohomology, or nonvanishing period, occurs in the input. -/
noncomputable section
namespace JSP1038
open Filter Cartan
open scoped Topology
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [NumberField K] {U L : Level K} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Gf K) V}

/-- A de Rham period map need only reflect exactness on closed n-forms.
H is the explicit singular homology over ℚ of Y U. -/
structure DeRhamLevel (U : Level K) (n : ℕ) where
  S : Slab
  degree : Submodule ℂ S.W
  [finite : FiniteDimensional ℚ (Period.H U n)]
  integrate : (degree ⊓ LinearMap.ker S.d : Submodule ℂ S.W) →ₗ[ℂ]
    Period.complexDual (Period.H U n)
  deRham : ∀ y, integrate y = 0 → y.val ∈ LinearMap.range S.d

/-- Input prior to the harmonicity and Stokes arguments. The invariant
tensors are faithful before taking cohomology. The scale allows arbitrary
normalizations of quotient measures at the different levels. -/
structure CuspLevel (U : Level K) (π : Representation ℂ (Gf K) V) (n : ℕ) where
  Y : DeRhamLevel U n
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
  form : invariants π U →ₗ[ℂ] Y.S.W
  graded : ∀ x, form x ∈ Y.degree
  dual : invariants π U → Y.S.W
  differential : ∀ x, frame.d (tensor x) = 0 → Y.S.d (form x) = 0
  hodge : ∀ x, frame.d (complement (tensor x)) = 0 → Y.S.d (dual x) = 0
  ends : ∀ x, Y.S.EndData (dual x)
  rapid : ∀ x, Tendsto (fun t => Y.S.flux t (form x)) atTop (𝓝 0)
  scale : ℂ
  nonzero : scale ≠ 0
  metric : ∀ x, Tendsto (fun t => Y.S.integral t (form x) (dual x)) atTop
    (𝓝 (scale * Frame.pair (tensor x) (tensor x)))

attribute [instance] CuspLevel.finI CuspLevel.ord CuspLevel.finJ CuspLevel.groupM CuspLevel.innerM
namespace CuspLevel
variable (C : CuspLevel U π n)

theorem closed (x : invariants π U) :
    C.Y.S.d (C.form x) = 0 ∧ C.Y.S.d (C.dual x) = 0 := by
  obtain ⟨hd,hq⟩ := C.frame.harmonic (C.equiv x) (C.character x)
  exact ⟨C.differential x hd,C.hodge x (C.frame.star_closed hq)⟩

theorem exact_iff (x : invariants π U) :
    C.form x ∈ LinearMap.range C.Y.S.d ↔ x = 0 := by
  constructor
  · intro he
    obtain ⟨ha,hb⟩ := C.closed x
    have e := Slab.stokes (C.ends x) ha hb (C.rapid x) (C.metric x) he
    have h := (mul_eq_zero.mp e).resolve_left C.nonzero
    exact C.faithful ((Frame.definite (congrArg Complex.re h)).trans (map_zero _).symm)
  · rintro rfl
    rw [map_zero]
    exact Submodule.zero_mem _

def closedForm : invariants π U →ₗ[ℂ]
    (C.Y.degree ⊓ LinearMap.ker C.Y.S.d : Submodule ℂ C.Y.S.W) :=
  C.form.codRestrict _ fun x => ⟨C.graded x,(C.closed x).1⟩

def cls : invariants π U →ₗ[ℂ] HC U n :=
  letI := C.Y.finite
  (Period.periods U n).symm.toLinearMap.comp (C.Y.integrate.comp C.closedForm)

theorem eval (x : invariants π U) :
    letI := C.Y.finite
    Period.periods U n (C.cls x) = C.Y.integrate (C.closedForm x) := by
  let := C.Y.finite
  simp [cls]

theorem injective : Function.Injective C.cls := by
  let := C.Y.finite
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  apply (C.exact_iff x).mp
  apply C.Y.deRham (C.closedForm x)
  rw [← C.eval,hx,map_zero]

/-- Translation acts on forms. Naturality of integration is tested on
singular homology, before the universal coefficient identification. -/
structure Pull (D : CuspLevel L π n) (g : Gf K) (a : Fits U L g) where
  map : (C.Y.degree ⊓ LinearMap.ker C.Y.S.d : Submodule ℂ C.Y.S.W) →ₗ[ℂ]
    (D.Y.degree ⊓ LinearMap.ker D.Y.S.d : Submodule ℂ D.Y.S.W)
  descend : ∀ x, map (C.closedForm x) = D.closedForm (shiftVector g a x)
  periods : ∀ y z, D.Y.integrate (map y) z =
    C.Y.integrate y (Period.pushH n (rightMap g a) z)

theorem natural (D : CuspLevel L π n) (g : Gf K) (a : Fits U L g) (P : C.Pull D g a)
    (x : invariants π U) : changeLevel n g a (C.cls x) = D.cls (shiftVector g a x) := by
  let := C.Y.finite
  let := D.Y.finite
  apply (Period.periods L n).injective
  apply LinearMap.ext
  intro z
  rw [Period.natural,C.eval,D.eval,← P.descend,P.periods]
end CuspLevel

structure CuspTower (π : Representation ℂ (Gf K) V) (n : ℕ) where
  good : Level K → Prop
  cofinal : ∀ U : Level K, ∃ L, good L ∧ L.val ≤ U.val
  smooth : ∀ x : V, ∃ U, x ∈ invariants π U
  level : ∀ U, good U → CuspLevel U π n
  pull : ∀ U L hu hl g (a : Fits U L g), (level U hu).Pull (level L hl) g a

def CuspTower.classes (C : CuspTower π n) : LevelClasses π n where
  good := C.good
  cofinal := C.cofinal
  smooth := C.smooth
  cls U h := (C.level U h).cls
  detect U h _x hx := (C.level U h).injective (hx.trans (map_zero _).symm)
  natural U L hu hl g a := (C.level U hu).natural (C.level L hl) g a (C.pull U L hu hl g a)

theorem cusp_to_total (C : CuspTower (Copies π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  paper_to_total C.classes
end JSP1038
