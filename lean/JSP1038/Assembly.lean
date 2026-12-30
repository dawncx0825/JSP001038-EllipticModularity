import JSP1038.Comparison

/-! The finite-level input is now formulated purely on group cohomology.
The naturality requirement involves every admissible translation, not just
spherical operators away from a finite set. -/
noncomputable section
namespace JSP1038
open Matrix
set_option maxHeartbeats 950000
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (Gf K) V} {n : ℕ}

abbrev RationalGroup (K : Type) [Field K] := GL (Fin 2) K

structure CoverTower (K : Type) [Field K] [NumberField K] where
  good : Level K → Prop
  cofinal : ∀ U : Level K, ∃ L, good L ∧ L.val ≤ U.val
  model : ∀ U, good U → CoverModel (RationalGroup K) U
  transport : ∀ U L hu hl g (a : Fits U L g),
    CoverModel.Above (model U hu) (model L hl) (rightMap g a)

structure GroupClasses (T : CoverTower K) (π : Representation ℂ (Gf K) V) (n : ℕ) where
  smooth : ∀ x : V, ∃ U, x ∈ invariants π U
  classes : ∀ U h, invariants π U →ₗ[ℂ] (T.model U h).groupStage n
  detect : ∀ U h, Function.Injective (classes U h)
  natural : ∀ U L hu hl g (a : Fits U L g) x,
    (T.transport U L hu hl g a).mapC n (classes U hu x) =
      classes L hl (shiftVector g a x)

variable {T : CoverTower K}

def GroupClasses.singular (D : GroupClasses T π n) : LevelClasses π n where
  good := T.good
  cofinal := T.cofinal
  smooth := D.smooth
  cls U h := ((T.model U h).iso n).symm.toLinearMap.comp (D.classes U h)
  detect U h x hx := by
    apply D.detect U h
    apply ((T.model U h).iso n).symm.injective
    rw [map_zero,map_zero]
    exact hx
  natural U L hu hl g a x := by
    apply ((T.model L hl).iso n).injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
      CoverModel.naturalC g a (T.transport U L hu hl g a),
      LinearEquiv.apply_symm_apply]
    exact D.natural U L hu hl g a x

theorem total_of_group_classes (D : GroupClasses T π n) :
    Embeds π (totalAction K) :=
  total_of_classes D.singular

theorem bottom_of_group_classes (D : GroupClasses T (Copies π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  paper_to_total D.singular

end JSP1038
