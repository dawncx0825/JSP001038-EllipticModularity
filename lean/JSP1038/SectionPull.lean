import JSP1038.GradedSections

/-! One graded Stokes formula supplies both identities in the truncation
argument. Pullback and the coefficient square do not use truncation data. -/
noncomputable section
namespace JSP1038.Adelic.Sections.ArchComplex
open CategoryTheory Filter
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K]
variable (A : ArchComplex K) (U : Level K)

def parity : Module.End ℂ (A.Total U) where
  toFun v k := (-1 : ℂ)^k • v k
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' r v := funext fun k => smul_comm ((-1 : ℂ)^k) r (v k)

theorem parity_sq (v : A.Total U) : A.parity U (A.parity U v) = v := by
  funext k
  change (-1 : ℂ)^k • (-1 : ℂ)^k • v k = _
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem parity_closed (v : A.Total U) (h : A.diff U v = 0) :
    A.diff U (A.parity U v) = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    have e : A.delta U k (v k) = 0 := congrFun h (k+1)
    change A.delta U k ((-1 : ℂ)^k • v k) = 0
    rw [map_smul,e,smul_zero]

structure Truncation where
  E : Type
  [addE : NormedAddCommGroup E]
  [modE : NormedSpace ℝ E]
  [completeE : CompleteSpace E]
  F : Type
  [addF : NormedAddCommGroup F]
  [modF : NormedSpace ℝ F]
  [completeF : CompleteSpace F]
  D : E →L[ℝ] F
  forget : E →L[ℝ] F
  trace : ℝ → A.Total U →+ E
  integral : ℝ → A.Total U →ₗ[ℂ] A.Total U →ₗ[ℂ] ℂ
  boundary : ℝ → A.Total U → F →L[ℝ] ℂ
  stokes : ∀ a b, ∀ᶠ t in atTop,
    integral t (A.diff U a) b + integral t (A.parity U a) (A.diff U b) =
      boundary t a (forget (trace t b))

attribute [instance] Truncation.addE Truncation.modE Truncation.completeE
  Truncation.addF Truncation.modF Truncation.completeF
variable {U} {L : Level K} {A}

def Truncation.slab (H : A.Truncation U) : Slab where
  W := A.Total U
  E := H.E
  F := H.F
  d := A.diff U
  dd := A.dd U
  D := H.D
  tangential t := H.forget.toLinearMap.toAddMonoidHom.comp (H.trace t)
  integral t := H.integral t
  boundary t a := H.boundary t a
  zero t a := map_zero _
  flux t a := (H.boundary t (A.parity U a)).comp H.forget
  lower t := H.trace t
  first a b hb := by
    filter_upwards [H.stokes a b] with t h
    rw [hb,map_zero,add_zero] at h
    exact h
  second a b ha := by
    filter_upwards [H.stokes (A.parity U a) b] with t h
    rw [A.parity_closed U a ha,A.parity_sq,map_zero,LinearMap.zero_apply,zero_add] at h
    exact h

structure Charts (A : ArchComplex K) (U : Level K) where
  analysis : A.Truncation U
  average : ∀ k, A.Average U k

namespace Charts
variable (P : A.Charts U) (B : Good U) (Q : A.Charts L) (D : Good L)
def forms : FormResolution (cover B) where
  S := P.analysis.slab
  degree := A.degree U
  raises := A.raises U
  R := A.resolution B P.average
  coeff := Iso.refl _
  up := A.up U
  inj := A.faithful U
  fixed := A.fixed U
  chain _ _ := rfl

def pull (n : ℕ) (g : Gf K) (a : Fits U L g) :
    (P.forms B).Pull (Q.forms D) (lift B D g a) n where
  map := {
    toFun := fun x => ⟨A.shift g a x.val,
      A.graded g a x.val (k := n) x.property.1, by
        change A.diff L (A.shift g a x.val) = 0
        have e : A.diff U x.val = 0 := x.property.2
        exact (A.commute g a x.val).trans ((congrArg (A.shift g a) e).trans (map_zero _))⟩
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  F := A.translate B D P.average Q.average g a
  on_forms _ := rfl
  on_components := by
    change (lift B D g a).morC.fM ≫ 𝟙 _ = 𝟙 _ ≫ (lift B D g a).morC.fM
    rw [Category.id_comp,Category.comp_id]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Gf K) V} {n : ℕ} {P B Q D}

/-- The form attached to a vector, evaluated at a finite argument y,
is obtained by first applying π(y), then evaluating at the identity. -/
def Realizes (d : Descent (P.forms B) π n) (φ : V → A.X n) :=
  ∀ x y, A.evaluate (U := U) n (d.eval (d.tensor x)) y = φ (π y x.val)

def translation (d : Descent (P.forms B) π n) (e : Descent (Q.forms D) π n)
    (φ : V → A.X n) (h : Realizes d φ) (k : Realizes e φ)
    (g : Gf K) (a : Fits U L g) : Descent.Translation d e g a (lift B D g a) where
  pull := P.pull B Q D n g a
  evaluation x := by
    change A.shift g a (d.eval (d.tensor x)) = e.eval (e.tensor (shiftVector g a x))
    refine A.eval_inj (A.graded g a _ (k := n) (d.graded x)) (e.graded _) (fun y => ?_)
    erw [A.evaluate_shift,h x (y*g),k (shiftVector g a x) y,map_mul]
    rfl

end Charts
end JSP1038.Adelic.Sections.ArchComplex
