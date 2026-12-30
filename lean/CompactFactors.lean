import CompactCoordinates

/-! Decompose the compact matrices from the double quotient into
single-place rotations and unitary matrices. -/
noncomputable section
namespace JSP1038.Direct
open Tangent Adelic NumberField NumberField.InfinitePlace.Completion
open AutomorphicRepresentation Matrix Realization.Model
open scoped Classical
set_option maxHeartbeats 5300000
variable {K : Type} [Field K] [NumberField K]

def CompactAt (g : Gi K) (w : InfinitePlace K) : Prop :=
  (evalArch w g)ᴴ * evalArch w g = 1 ∧ (w.IsReal → (evalArch w g).det = 1)

omit [NumberField K] in
theorem single_at (w : InfinitePlace K) {𝕜 : Type} [RCLike 𝕜]
    (e : w.Completion ≃+* 𝕜) (x : GL (Fin 2) w.Completion) :
    singlePlace w e (GeneralLinearGroup.map e.toRingHom x) = Function.update (1 : Gi K) w x := by
  unfold singlePlace
  have h : GeneralLinearGroup.map e.symm.toRingHom (GeneralLinearGroup.map e.toRingHom x) = x := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact e.symm_apply_apply (x.val i j)
  rw [h]

theorem special (x : GL (Fin 2) ℝ)
    (h : (Complex.ofRealHom.mapMatrix x.val)ᴴ * Complex.ofRealHom.mapMatrix x.val = 1)
    (d : (Complex.ofRealHom.mapMatrix x.val).det = 1) : x.val ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff']
  have a : (Complex.ofRealHom.mapMatrix x.val)ᴴ = Complex.ofRealHom.mapMatrix (star x.val) := by
    ext i j
    simp [star_eq_conjTranspose]
  rw [a,← map_mul,← map_one (Complex.ofRealHom.mapMatrix :
    Matrix (Fin 2) (Fin 2) ℝ →+* Mat)] at h
  rw [← RingHom.map_det] at d
  constructor
  · ext i j
    exact Complex.ofReal_injective (congrArg (fun M => M i j) h)
  · exact Complex.ofReal_injective (d.trans Complex.ofReal_one.symm)

theorem real_at (g : Gi K) (w : Rv K) (h : CompactAt g w.val) :
    ∃ k : SO, atReal w k = Function.update (1 : Gi K) w.val (g w.val) := by
  let e := ringEquivRealOfIsReal w.property
  let x := GeneralLinearGroup.map e.toRingHom (g w.val)
  have c : Complex.ofRealHom.mapMatrix x.val = evalArch w.val g := by
    ext i j
    exact extensionEmbeddingOfIsReal_apply w.property _
  have m := special x (by rw [c]; exact h.1) (by rw [c]; exact h.2 w.property)
  let k : SO := ⟨x.val,m⟩
  have eq : RealVector.asGL k = x := Units.ext rfl
  refine ⟨k,?_⟩
  rw [atReal,eq]
  exact single_at w.val e (g w.val)

theorem complex_at (g : Gi K) (w : Cv K) (h : CompactAt g w.val) :
    ∃ k : UnitaryMatrices 2 ℂ, atComplex w k = Function.update (1 : Gi K) w.val (g w.val) := by
  let e := ringEquivComplexOfIsComplex w.property
  let x := GeneralLinearGroup.map e.toRingHom (g w.val)
  have m : x.val ∈ unitaryGroup (Fin 2) ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    exact h.1
  exact ⟨⟨x,m⟩,single_at w.val e (g w.val)⟩

end JSP1038.Direct
#print axioms JSP1038.Direct.real_at
#print axioms JSP1038.Direct.complex_at
