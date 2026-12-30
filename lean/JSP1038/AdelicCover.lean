import JSP1038.Paper
import Mathlib.Topology.Covering.Quotient

/-! Remove just the right equivalence from the adelic space. The left
GL₂(K)-orbit space recovers the exact double quotient from Tower. -/
noncomputable section
namespace JSP1038.Adelic
open CategoryTheory Topology
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [NumberField K] {U L : Level K}

def rel (U : Level K) (x y : G K) := ∃ b : G K, b.1 ∈ U.val ∧ atInfinity b.2 ∧ y = x * b
abbrev X (U : Level K) := Quot (rel U)
def mk (U : Level K) (x : G K) : X U := Quot.mk _ x

theorem diag_one : diagonal (1 : RationalGroup K) = 1 := by
  apply Prod.ext
  · exact map_one _
  · funext v; exact map_one _

theorem diag_mul (g h : RationalGroup K) : diagonal (g*h) = diagonal g * diagonal h := by
  apply Prod.ext
  · exact map_mul _ _ _
  · funext v; exact map_mul _ _ _

def act (g : RationalGroup K) : X U → X U :=
  Quot.lift (fun x => mk U (diagonal g * x)) (by
    rintro x _ ⟨b,h,i,rfl⟩
    exact Quot.sound ⟨b,h,i,(mul_assoc _ _ _).symm⟩)

instance action : MulAction (RationalGroup K) (X U) where
  smul := act
  one_smul x := by
    induction x using Quot.inductionOn with
    | h x => change mk U (diagonal 1 * x) = mk U x; rw [diag_one,one_mul]
  mul_smul g h x := by
    induction x using Quot.inductionOn with
    | h x =>
      change mk U (diagonal (g*h) * x) = mk U (diagonal g * (diagonal h * x))
      rw [diag_mul,mul_assoc]

theorem act_mk (g : RationalGroup K) (x : G K) :
    g • mk U x = mk U (diagonal g * x) := rfl

instance continuousAction : ContinuousConstSMul (RationalGroup K) (X U) where
  continuous_const_smul _g :=
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_const.mul continuous_id))

def p (U : Level K) : X U → Y U :=
  Quot.lift (point U) (by
    rintro x _ ⟨b,h,i,rfl⟩
    exact Quot.sound ⟨1,b,h,i,by rw [diag_one,one_mul]⟩)

theorem quotient (U : Level K) : IsQuotientMap (p U) :=
  IsQuotientMap.of_comp (f := mk U) continuous_quot_mk
    (continuous_quot_lift _ continuous_quot_mk) isQuotientMap_quot_mk

theorem over (g : RationalGroup K) (x : X U) : p U (g • x) = p U x := by
  induction x using Quot.inductionOn with
  | h x =>
    apply Eq.symm
    refine Quot.sound ⟨g,1,U.val.one_mem,?_,(mul_one _).symm⟩
    refine ⟨1,one_pos,fun v => ?_⟩
    simp

def orbit (U : Level K) : Y U → Quotient (MulAction.orbitRel (RationalGroup K) (X U)) :=
  Quot.lift (fun x => Quotient.mk _ (mk U x)) (by
    rintro x _ ⟨g,b,h,i,rfl⟩
    apply Eq.symm
    apply Quotient.eq''.mpr
    exact ⟨g,Quot.sound ⟨b,h,i,rfl⟩⟩)

theorem orbit_p (x : X U) : orbit U (p U x) = Quotient.mk _ x := by
  induction x using Quot.inductionOn; rfl

theorem fibers {x y : X U} : p U x = p U y ↔ x ∈ MulAction.orbit (RationalGroup K) y := by
  constructor
  · intro h
    have e := congrArg (orbit U) h
    rw [orbit_p,orbit_p] at e
    exact Quotient.exact e
  · rintro ⟨g,rfl⟩
    exact over g y

def shift (g : Gf K) (a : Fits U L g) : TopCat.of (X L) ⟶ TopCat.of (X U) :=
  TopCat.ofHom ⟨Quot.lift (fun x => mk U (x * (g,1))) (by
    rintro x _ ⟨b,h,i,rfl⟩
    refine Quot.sound ⟨(g⁻¹ * b.1 * g,b.2),a _ h,i,?_⟩
    apply Prod.ext
    · simp only [Prod.fst_mul, mul_assoc, mul_inv_cancel_left]
    · simp only [Prod.snd_mul,mul_one]),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.mul continuous_const))⟩

structure Good (U : Level K) where
  lc : LocallyCompactSpace (X U)
  haus : T2Space (X U)
  proper : ProperlyDiscontinuousSMul (RationalGroup K) (X U)
  free : IsCancelSMul (RationalGroup K) (X U)
  cones : Cones (TopCat.of (X U))

theorem covering (h : Good U) : IsQuotientCoveringMap (p U) (RationalGroup K) := by
  let := h.lc
  let := h.haus
  let := h.proper
  let := h.free
  exact (quotient U).isQuotientCoveringMap_of_properlyDiscontinuousSMul fibers

def cover (h : Good U) : FreeCover (RationalGroup K) U where
  X := TopCat.of (X U)
  p := TopCat.ofHom ⟨p U,(quotient U).continuous⟩
  cov := (covering h).isCoveringMap
  sur := (quotient U).surjective
  deck g := TopCat.ofHom ⟨fun x => g⁻¹ • x,continuous_const_smul _⟩
  mul g k := TopCat.ext fun x => by
    change (g*k)⁻¹ • x = k⁻¹ • g⁻¹ • x
    rw [mul_inv_rev,mul_smul]
  over g := TopCat.ext fun x => over _ x
  trans x y e := by
    obtain ⟨g,hg⟩ := fibers.mp (show p U y = p U x from e.symm)
    exact ⟨g⁻¹,by change (g⁻¹)⁻¹ • x = y; rw [inv_inv]; exact hg⟩
  free x := by
    intro g k e
    exact inv_injective (h.free.right_cancel' _ _ x e)
  cones := h.cones

def lift (u : Good U) (l : Good L) (g : Gf K) (a : Fits U L g) :
    FreeCover.Lift (cover u) (cover l) (rightMap g a) where
  top := shift g a
  square := by
    apply TopCat.ext
    intro x
    change X L at x
    induction x using Quot.inductionOn; rfl
  equiv k := by
    apply TopCat.ext
    intro x
    change X L at x
    induction x using Quot.inductionOn with
    | h x =>
      change mk U (diagonal k⁻¹ * x * (g,1)) = mk U (diagonal k⁻¹ * (x * (g,1)))
      rw [mul_assoc]

def tower (cofinal : ∀ U : Level K, ∃ L, Nonempty (Good L) ∧ L.val ≤ U.val) : FreeTower K where
  good L := Nonempty (Good L)
  cofinal := cofinal
  cover _ h := cover (Classical.choice h)
  lift _ _ u l := lift (Classical.choice u) (Classical.choice l)


def finitePart (U : Level K) : X U → Gf K ⧸ U.val :=
  Quot.lift (fun x => (x.1 : Gf K ⧸ U.val)) (by
    rintro x _ ⟨b,h,_,rfl⟩
    apply QuotientGroup.eq.mpr
    simpa using h)

theorem stabilizer_test (a : RationalGroup K) (x : G K)
    (h : a • mk U x = mk U x) :
    x.1⁻¹ * (diagonal a).1 * x.1 ∈ U.val := by
  have e := congrArg (finitePart U) h.symm
  rw [mul_assoc]
  exact QuotientGroup.eq.mp e

def NeatTest (U : Level K) :=
  ∀ a : RationalGroup K, ∀ x : Gf K, IsOfFinOrder a →
    x⁻¹ * (diagonal a).1 * x ∈ U.val → a = 1

theorem free_of_test (test : NeatTest U) (proper : ProperlyDiscontinuousSMul
    (RationalGroup K) (X U)) : IsCancelSMul (RationalGroup K) (X U) := by
  let := proper
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro a y h
  let H := MulAction.stabilizer (RationalGroup K) y
  have : Finite H := (ProperlyDiscontinuousSMul.finite_stabilizer' (RationalGroup K) y).to_subtype
  have hf : IsOfFinOrder a := by
    obtain ⟨m,hm,e⟩ := (isOfFinOrder_of_finite (⟨a,h⟩ : H)).exists_pow_eq_one
    have eq := congrArg H.subtype e
    rw [map_pow,map_one] at eq
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,eq⟩
  clear this
  induction y using Quot.inductionOn with
  | h x => exact test a x.1 hf (stabilizer_test a x h)

theorem finer (a : L.val ≤ U.val)
    (proper : ProperlyDiscontinuousSMul (RationalGroup K) (X U)) :
    ProperlyDiscontinuousSMul (RationalGroup K) (X L) := by
  let r : X L → X U := shift 1 (fits_one a)
  have cont : Continuous r := (shift 1 (fits_one a)).hom.continuous
  have equiv : ∀ (g : RationalGroup K) (x : X L), r (g • x) = g • r x := by
    intro g x
    induction x using Quot.inductionOn with
    | h x =>
      change mk U (diagonal g * x * (1,1)) = mk U (diagonal g * (x * (1,1)))
      rw [mul_assoc]
  constructor
  intro P Q hp hq
  apply (proper.finite_disjoint_inter_image (hp.image cont) (hq.image cont)).subset
  rintro g ⟨_,⟨x,hx,rfl⟩,hx'⟩
  exact ⟨r (g • x),⟨r x,⟨x,hx,rfl⟩,(equiv g x).symm⟩,⟨_,hx',rfl⟩⟩

structure Geometry (U : Level K) where
  test : NeatTest U
  proper : ProperlyDiscontinuousSMul (RationalGroup K) (X U)
  lc : ∀ L : Level K, L.val ≤ U.val → LocallyCompactSpace (X L)
  haus : ∀ L : Level K, L.val ≤ U.val → T2Space (X L)
  cones : ∀ L : Level K, L.val ≤ U.val → Cones (TopCat.of (X L))

def Geometry.good (A : Geometry U) (h : L.val ≤ U.val) : Good L where
  lc := A.lc L h
  haus := A.haus L h
  proper := finer h A.proper
  free := free_of_test (fun a x ha hx => A.test a x ha (h hx)) (finer h A.proper)
  cones := A.cones L h

def Geometry.tower (A : Geometry U) : FreeTower K where
  good L := L.val ≤ U.val
  cofinal L := by
    obtain ⟨P,h,k⟩ := refine_two U L
    exact ⟨P,h,k⟩
  cover _ h := cover (A.good h)
  lift _ _ u l := lift (A.good u) (A.good l)
end JSP1038.Adelic

namespace JSP1038.Adelic
open scoped TensorProduct
variable {K : Type} [Field K] [NumberField K] {U : Level K}
  {V : Type} [AddCommGroup V] [Module ℂ V]

local instance (A : Arch K) : AddCommGroup (A.W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem realization (π : Representation ℂ (Gf K) V)
    (s : ∀ x, ∃ L, x ∈ invariants π L) (A : Arch K) (geo : Geometry U)
    (P : PaperData geo.tower (A.action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  A.paper π s geo.tower P
end JSP1038.Adelic
