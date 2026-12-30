import JSP1038.Gram

/-! Lifting real-compatible complex coordinates through the chosen embeddings. -/
noncomputable section
namespace JSP1038.Adelic.Gram
open NumberField InfinitePlace InfinitePlace.Completion Matrix Tangent Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] (v : InfinitePlace K)

theorem real_entry (hv : v.IsReal) (x : v.Completion) :
    conj (extensionEmbedding v x) = extensionEmbedding v x := by
  rw [← extensionEmbeddingOfIsReal_apply hv,Complex.conj_ofReal]

theorem real_det (hv : v.IsReal) (g : Gi K) :
    conj (evalArch v g).det = (evalArch v g).det := by
  have h (i j : Fin 2) : conj (evalArch v g i j) = evalArch v g i j :=
    real_entry v hv _
  rw [det_fin_two,map_sub,map_mul,map_mul,h,h,h,h]

theorem real_off (hv : v.IsReal) (g : Gi K) :
    conj (off (evalArch v g)) = off (evalArch v g) := by
  have h (i j : Fin 2) : conj (evalArch v g i j) = evalArch v g i j :=
    real_entry v hv _
  simp [off,form,Matrix.mul_apply,Fin.sum_univ_two,h]

theorem exists_entry (z : ℂ) (hz : v.IsReal → conj z = z) :
    ∃ a, extensionEmbedding v a = z := by
  rcases v.isReal_or_isComplex with r|c
  · obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp (hz r)
    obtain ⟨a,ha⟩ := surjective_extensionEmbeddingOfIsReal r x
    exact ⟨a,by rw [← extensionEmbeddingOfIsReal_apply r,ha,hx]⟩
  · exact surjective_extensionEmbedding_of_isComplex c z

variable {T : Type}

def liftMat (A : T → Mat) (h : ∀ t i j, v.IsReal → conj (A t i j) = A t i j) (t : T) :
    Matrix (Fin 2) (Fin 2) v.Completion :=
  Matrix.of fun i j => (exists_entry v _ (h t i j)).choose

theorem lift_entry (A : T → Mat) (h : ∀ t i j, v.IsReal → conj (A t i j) = A t i j) (t : T) (i j : Fin 2) :
    extensionEmbedding v (liftMat v A h t i j) = A t i j :=
  (exists_entry v _ (h t i j)).choose_spec

theorem lift_eq (A : T → Mat) (h : ∀ t i j, v.IsReal → conj (A t i j) = A t i j) (t : T) :
    (liftMat v A h t).map (extensionEmbedding v) = A t := by
  ext i j; exact lift_entry v A h t i j

theorem lift_det (A : T → Mat) (h : ∀ t i j, v.IsReal → conj (A t i j) = A t i j) (d : ∀ t, (A t).det ≠ 0) (t : T) :
    (liftMat v A h t).det ≠ 0 := by
  intro e
  apply d t
  have p := (extensionEmbedding v).map_det (liftMat v A h t)
  change _ = ((liftMat v A h t).map (extensionEmbedding v)).det at p
  rwa [e,map_zero,lift_eq,eq_comm] at p

def liftGL (A : T → Mat) (h : ∀ t i j, v.IsReal → conj (A t i j) = A t i j) (d : ∀ t, (A t).det ≠ 0) (t : T) : GL (Fin 2) v.Completion :=
  GeneralLinearGroup.mkOfDetNeZero _ (lift_det v A h d t)

theorem continuous_lift [TopologicalSpace T] (A : T → Mat) (h : ∀ t i j, v.IsReal → conj (A t i j) = A t i j) (d : ∀ t, (A t).det ≠ 0)
    (c : Continuous A) : Continuous (liftGL v A h d) := by
  have u : Continuous (liftMat v A h) := by
    apply continuous_matrix
    intro i j
    rw [(isometry_extensionEmbedding v).isEmbedding.continuous_iff]
    simp only [Function.comp_def,lift_entry]
    exact c.matrix_elem i j
  apply Units.continuous_iff.mpr
  refine ⟨u,?_⟩
  simp only [Matrix.coe_units_inv]
  change Continuous (fun t => (liftMat v A h t)⁻¹)
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (continuousAt_matrix_inv _ _).comp u.continuousAt
  simp_rw [show (Ring.inverse : v.Completion → v.Completion) = Inv.inv from
    funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (lift_det v A h d t)

open Classical in
def orient (g : Gi K) : ℂ :=
  if v.IsReal then (evalArch v g).det / (‖(evalArch v g).det‖ : ℂ) else 1

theorem orient_real (hv : v.IsReal) (g : Gi K) :
    orient v g = (evalArch v g).det / (‖(evalArch v g).det‖ : ℂ) := by
  simp [orient,hv]

theorem orient_sign (g : Gi K) : orient v g = 1 ∨ orient v g = -1 := by
  by_cases hv : v.IsReal
  · apply eq_or_eq_neg_of_sq_eq_sq
    rw [orient_real v hv,div_pow,one_pow,div_eq_iff (by
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eval_det v g)))),
      one_mul,← form_det,form,det_mul,det_conjTranspose,Complex.star_def,real_det v hv,sq]
  · exact Or.inl (by simp [orient,hv])

theorem orient_norm (g : Gi K) : ‖orient v g‖ = 1 := by
  rcases orient_sign v g with h|h <;> simp [h]

theorem orient_cont : Continuous (orient v) := by
  change Continuous (fun g : Gi K => orient v g)
  by_cases hv : v.IsReal
  · simp only [orient,hv,ite_true]
    exact (eval_cont v).matrix_det.div
      (Complex.continuous_ofReal.comp (eval_cont v).matrix_det.norm)
      (fun g => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eval_det v g)))
  · simp only [orient,hv,ite_false]; exact continuous_const

theorem orient_mul (g b : Gi K) {r : ℝ} (hr : 0 < r)
    (u : (evalArch v b)ᴴ * evalArch v b = (r : ℂ)^2 • (1 : Mat))
    (e : v.IsReal → (evalArch v b).det = (r : ℂ)^2) :
    orient v (g*b) = orient v g := by
  by_cases hv : v.IsReal
  · have k := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [orient_real v hv,orient_real v hv,map_mul,det_mul,norm_mul,gram_det _ _ u,e hv,
      Complex.ofReal_mul,Complex.ofReal_pow]
    exact mul_div_mul_right _ _ (pow_ne_zero _ k)
  · simp [orient,hv]

end JSP1038.Adelic.Gram
