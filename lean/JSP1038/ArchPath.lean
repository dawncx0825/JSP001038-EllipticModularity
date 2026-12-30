import JSP1038.ArchLift

/-! Normalised lower triangular representatives for all archimedean places.
Only one positive scalar is removed from the product. -/
noncomputable section
namespace JSP1038.Adelic.Gram
open NumberField Matrix Tangent Topology
open scoped ComplexConjugate unitInterval
set_option maxHeartbeats 2000000

def blend (t : I) (x : ℝ) := 1 - t.val + t.val * x

theorem blend_pos (t : I) {x : ℝ} (hx : 0 < x) : 0 < blend t x := by
  unfold blend
  rcases t.property.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos h hx)

variable {K : Type} [Field K] (w v : InfinitePlace K)
def size (g : Gi K) := len (evalArch w g)
theorem size_pos (g : Gi K) : 0 < size w g := len_pos (eval_det w g)

def stage (p : I × Gi K) : Mat :=
  let A := evalArch v p.2
  let r := size w p.2
  tri (blend p.1 (len A / r)) (p.1.val * (off A / r))
    (blend p.1 (height A / r)) (orient v p.2)

theorem real_stage (p : I × Gi K) (i j : Fin 2) (hv : v.IsReal) :
    conj (stage w v p i j) = stage w v p i j := by
  have h : conj (orient v p.2) = orient v p.2 := by
    rcases orient_sign v p.2 with e|e <;> simp [e]
  fin_cases i <;> fin_cases j <;> simp [stage,tri,real_off v hv,h]

theorem stage_det (p : I × Gi K) : (stage w v p).det ≠ 0 := by
  have e : orient v p.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [orient_norm]; exact one_ne_zero)
  have r := size_pos w p.2
  have h := eval_det v p.2
  rw [stage,tri_det]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (blend_pos _ (div_pos (len_pos h) r)).ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (blend_pos _ (div_pos (height_pos h) r)).ne') e)

theorem len_cont : Continuous (fun g : Gi K => len (evalArch v g)) :=
  (Complex.continuous_re.comp (((eval_cont v).mul (eval_cont v).matrix_conjTranspose).matrix_elem 0 0)).sqrt

theorem stage_cont : Continuous (stage w v) := by
  have a := (eval_cont v).comp (continuous_snd (X := I) (Y := Gi K))
  have l : Continuous (fun p : I × Gi K => len (evalArch v p.2)) :=
    (len_cont v).comp continuous_snd
  have s : Continuous (fun p : I × Gi K => size w p.2) :=
    (len_cont w).comp continuous_snd
  have ns (p : I × Gi K) := (size_pos w p.2).ne'
  have nl (p : I × Gi K) := (len_pos (eval_det v p.2)).ne'
  have o : Continuous (fun p : I × Gi K => off (evalArch v p.2)) :=
    ((a.mul a.matrix_conjTranspose).matrix_elem 1 0).div
      (Complex.continuous_ofReal.comp l) (fun p => Complex.ofReal_ne_zero.mpr (nl p))
  have y : Continuous (fun p : I × Gi K => height (evalArch v p.2)) :=
    a.matrix_det.norm.div l nl
  have r := l.div s ns
  have b := y.div s ns
  have z := o.div (Complex.continuous_ofReal.comp s)
    (fun p => Complex.ofReal_ne_zero.mpr (ns p))
  have e : Continuous (fun p : I × Gi K => orient v p.2) := (orient_cont v).comp continuous_snd
  apply continuous_matrix
  intro i j
  have t : Continuous (fun p : I × Gi K => p.1.val) := continuous_subtype_val.comp continuous_fst
  have q : Continuous (fun p : I × Gi K => 1 - p.1.val) := continuous_const.sub t
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_ofReal.comp (q.add (t.mul r))
  · exact continuous_const
  · exact (Complex.continuous_ofReal.comp t).mul z
  · exact (Complex.continuous_ofReal.comp (q.add (t.mul b))).mul e

def path (p : I × Gi K) : Gi K := fun a =>
  liftGL a (stage w a) (real_stage w a) (stage_det w a) p

theorem path_cont : Continuous (path w) :=
  continuous_pi fun a => continuous_lift a _ _ _ (stage_cont w a)

theorem path_eval (p : I × Gi K) : evalArch v (path w p) = stage w v p :=
  lift_eq v (stage w v) (real_stage w v) p

theorem stage_invariant (t : I) (g b : Gi K) (h : atInfinity b) :
    stage w v (t,g*b) = stage w v (t,g) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨a,z,d⟩ := scale (evalArch v g) (evalArch v b) hr (h v).1
  have s : size w (g*b) = size w g * r := by
    rw [size,map_mul]; exact (scale _ _ hr (h w).1).1
  simp only [stage,s,orient_mul v g b hr (h v).1 (h v).2,map_mul,a,z,d,
    Complex.ofReal_mul,mul_div_mul_right _ _ hr.ne',
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem path_invariant (t : I) (g b : Gi K) (h : atInfinity b) :
    path w (t,g*b) = path w (t,g) := by
  funext u
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply (InfinitePlace.Completion.extensionEmbedding u).injective
  exact congrArg (fun M : Mat => M i j)
    ((path_eval w u (t,g*b)).trans ((stage_invariant w u t g b h).trans
      (path_eval w u (t,g)).symm))

theorem at_zero (g : Gi K) : stage w v (0,g) = tri 1 0 1 (orient v g) := by
  simp [stage,blend]

theorem at_one (g : Gi K) :
    stage w v (1,g) = (size w g : ℂ)⁻¹ •
      tri (len (evalArch v g)) (off (evalArch v g)) (height (evalArch v g)) (orient v g) := by
  simpa [stage,blend] using tri_scale (len (evalArch v g)) (off (evalArch v g))
    (height (evalArch v g)) (orient v g) (size w g)

theorem final_form (g : Gi K) :
    form (stage w v (1,g)) = ((size w g : ℂ)⁻¹)^2 • form (evalArch v g) := by
  rw [at_one,form,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,← sq,← form,
    reconstruct (eval_det v g) (orient_norm v g)]

theorem final_det (g : Gi K) (hv : v.IsReal) :
    (stage w v (1,g)).det = ((size w g : ℂ)⁻¹)^2 * (evalArch v g).det := by
  rw [at_one,det_smul,Fintype.card_fin,reconstruct_det (eval_det v g),orient_real v hv,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eval_det v g)))]

theorem endpoint (g : Gi K) : atInfinity (g⁻¹ * path w (1,g)) := by
  refine ⟨(size w g)⁻¹,inv_pos.mpr (size_pos w g),fun u => ?_⟩
  have e : evalArch u g⁻¹ * evalArch u g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have nz := pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.mpr (size_pos w g).ne'))
  change (evalArch u (g⁻¹ * path w (1,g)))ᴴ * evalArch u (g⁻¹ * path w (1,g)) = _ ∧
    (u.IsReal → (evalArch u (g⁻¹ * path w (1,g))).det = _)
  rw [map_mul,path_eval,Complex.ofReal_inv]
  constructor
  · have q : form (evalArch u g⁻¹ * stage w u (1,g)) = ((size w g : ℂ)⁻¹)^2 • (1 : Mat) := by
      rw [mul_form,final_form,Matrix.mul_smul,Matrix.smul_mul,← mul_form,e,form,
        conjTranspose_one,mul_one]
    have f := swap (A := (evalArch u g⁻¹ * stage w u (1,g))ᴴ) nz
    rw [conjTranspose_conjTranspose] at f
    simpa only [form,conjTranspose_conjTranspose] using f q
  · intro hu
    have d := congrArg Matrix.det e
    rw [det_mul,det_one] at d
    rw [det_mul,final_det w u g hu,mul_left_comm,d,mul_one]

end JSP1038.Adelic.Gram
