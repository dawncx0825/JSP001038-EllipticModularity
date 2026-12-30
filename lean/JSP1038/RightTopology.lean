import JSP1038.Tangent
import Mathlib.Topology.Algebra.Group.Units

/-! Local compactness and separation of the actual right quotient.
There is one common real dilation, even for mixed signature. -/
noncomputable section
namespace JSP1038.Adelic
open Matrix NumberField Topology
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K]
def evalArch (v : InfinitePlace K) : Gi K →* Tangent.Mat where
  toFun g := (g v).val.map (InfinitePlace.Completion.extensionEmbedding v)
  map_one' := by simp
  map_mul' := by intro a b; simp [Matrix.map_mul]

omit [NumberField K] in
theorem eval_cont (v : InfinitePlace K) : Continuous (evalArch v) :=
  (Units.continuous_val.comp (continuous_apply v)).matrix_map
    (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous

omit [NumberField K] in
theorem eval_det (v : InfinitePlace K) (g : Gi K) : (evalArch v g).det ≠ 0 := by
  have h : IsUnit (evalArch v g) :=
    ⟨⟨_,evalArch v g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
      by rw [← map_mul,inv_mul_cancel,map_one]⟩,rfl⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero

theorem gram_det (A : Tangent.Mat) (r : ℝ)
    (h : Aᴴ * A = (r ^ 2 : ℂ) • (1 : Tangent.Mat)) : ‖A.det‖ = r^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  have e := congrArg Matrix.det h
  rw [det_mul,det_conjTranspose,det_smul,det_one,mul_one,Fintype.card_fin,
    _root_.mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] at e
  exact_mod_cast e

theorem closed_infinity : IsClosed {g : Gi K | atInfinity g} := by
  let w : InfinitePlace K := Classical.arbitrary _
  let s : Gi K → ℝ := fun g => ‖(evalArch w g).det‖
  have sc : Continuous (fun g => (s g : ℂ)) :=
    Complex.continuous_ofReal.comp (eval_cont w).matrix_det.norm
  have eq : {g : Gi K | atInfinity g} =
      ⋂ v : InfinitePlace K, ({g | (evalArch v g)ᴴ * evalArch v g = (s g : ℂ) • (1 : Tangent.Mat)}
        ∩ ⋂ _ : v.IsReal, {g | (evalArch v g).det = (s g : ℂ)}) := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
    constructor
    · rintro ⟨r,_,h⟩ v
      have e : (s g : ℂ) = (r : ℂ)^2 := by
        rw [← Complex.ofReal_pow]; exact congrArg Complex.ofReal (gram_det _ r (h w).1)
      rw [e]
      exact h v
    · intro h
      have hp : 0 < s g := norm_pos_iff.mpr (eval_det w g)
      refine ⟨Real.sqrt (s g),Real.sqrt_pos.mpr hp,fun v => ?_⟩
      simp only [← Complex.ofReal_pow,Real.sq_sqrt hp.le]
      exact h v
  rw [eq]
  apply isClosed_iInter
  intro v
  apply IsClosed.inter (isClosed_eq ((eval_cont v).matrix_conjTranspose.mul (eval_cont v))
    (sc.smul continuous_const))
  exact isClosed_iInter fun _ => isClosed_eq (eval_cont v).matrix_det sc

omit [NumberField K] in
theorem infinity_mul {g h : Gi K} (a : atInfinity g) (b : atInfinity h) : atInfinity (g*h) := by
  obtain ⟨r,hr,u⟩ := a
  obtain ⟨s,hs,v⟩ := b
  refine ⟨r*s,mul_pos hr hs,fun w => ?_⟩
  let m := evalArch w
  change (m (g*h))ᴴ * m (g*h) = _ ∧ (w.IsReal → (m (g*h)).det = _)
  have g0 : (m g)ᴴ * m g = (r ^ 2 : ℂ) • (1 : Tangent.Mat) := (u w).1
  have h0 : (m h)ᴴ * m h = (s ^ 2 : ℂ) • (1 : Tangent.Mat) := (v w).1
  rw [map_mul, Complex.ofReal_mul, mul_pow, conjTranspose_mul, mul_assoc,
    ← mul_assoc (m g)ᴴ, g0, Matrix.smul_mul, one_mul, Matrix.mul_smul, h0, smul_smul]
  refine ⟨rfl,fun t => ?_⟩
  rw [det_mul]
  exact congrArg₂ (· * ·) ((u w).2 t) ((v w).2 t)

omit [NumberField K] in
theorem infinity_inv {g : Gi K} (a : atInfinity g) : atInfinity g⁻¹ := by
  obtain ⟨r,hr,u⟩ := a
  refine ⟨r⁻¹,inv_pos.mpr hr,fun w => ?_⟩
  let m := evalArch w
  change (m g⁻¹)ᴴ * m g⁻¹ = _ ∧ (w.IsReal → (m g⁻¹).det = _)
  have g0 : (m g)ᴴ * m g = (r ^ 2 : ℂ) • (1 : Tangent.Mat) := (u w).1
  have gg : m g * m g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [Complex.ofReal_inv,inv_pow]
  constructor
  · have e := congrArg (fun A : Tangent.Mat => (m g⁻¹)ᴴ * A * m g⁻¹) g0
    rw [← mul_assoc, ← conjTranspose_mul, gg, conjTranspose_one, one_mul, gg,
      Matrix.mul_smul,mul_one,Matrix.smul_mul] at e
    exact (inv_smul_eq_iff₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))).mpr e |>.symm
  · intro hw
    have h := congrArg Matrix.det gg
    have d : (m g).det = (r : ℂ)^2 := (u w).2 hw
    rw [det_mul,det_one,d] at h
    exact (inv_eq_of_mul_eq_one_right h).symm

def rightGroup (U : Level K) : Subgroup (G K) where
  carrier := {g | g.1 ∈ U.val ∧ atInfinity g.2}
  one_mem' := ⟨U.val.one_mem,1,one_pos,fun _ => by simp⟩
  mul_mem' a b := ⟨U.val.mul_mem a.1 b.1, infinity_mul a.2 b.2⟩
  inv_mem' a := ⟨U.val.inv_mem a.1, infinity_inv a.2⟩

theorem closed_right (U : Level K) : IsClosed (rightGroup U : Set (G K)) :=
  ((U.val.isClosed_of_isOpen U.property.1).preimage continuous_fst).inter
    (closed_infinity.preimage continuous_snd)

theorem lc_group (U : Level K) : LocallyCompactSpace (G K) := by
  let : LocallyCompactSpace (Gf K) :=
    U.property.2.locallyCompactSpace_of_mem_nhds_of_group (U.property.1.mem_nhds U.val.one_mem)
  let : ∀ v : InfinitePlace K, LocallyCompactSpace (Matrix (Fin 2) (Fin 2) v.Completion) :=
    fun v => inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → v.Completion))
  let : ∀ v : InfinitePlace K, LocallyCompactSpace (GL (Fin 2) v.Completion) :=
    fun v => inferInstanceAs (LocallyCompactSpace (Matrix (Fin 2) (Fin 2) v.Completion)ˣ)
  infer_instance

theorem mk_eq_iff (U : Level K) (x y : G K) : mk U x = mk U y ↔ x⁻¹ * y ∈ rightGroup U := by
  constructor
  · let q : X U → G K ⧸ rightGroup U := Quot.lift (fun z => (z : G K ⧸ rightGroup U)) (by
      rintro z _ ⟨b,h,i,rfl⟩
      apply QuotientGroup.eq.mpr
      rw [inv_mul_cancel_left]
      exact ⟨h,i⟩)
    intro h
    exact QuotientGroup.eq.mp (congrArg q h)
  · intro h
    exact Quot.sound ⟨x⁻¹ * y,h.1,h.2,(mul_inv_cancel_left x y).symm⟩

theorem mk_open (U : Level K) : IsOpenQuotientMap (mk U) := by
  have h : IsQuotientMap (mk U) := isQuotientMap_quot_mk
  refine ⟨h.surjective,h.continuous,fun s hs => h.isOpen_preimage.mp ?_⟩
  let q : G K → G K ⧸ rightGroup U := QuotientGroup.mk
  have e : mk U ⁻¹' (mk U '' s) = q ⁻¹' (q '' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_image,mk_eq_iff,q,QuotientGroup.eq]
  rw [e]
  exact (QuotientGroup.isOpenMap_coe _ hs).preimage (QuotientGroup.isQuotientMap_mk _).continuous

theorem lc_right (U : Level K) : LocallyCompactSpace (X U) := by
  let := lc_group U
  exact (mk_open U).locallyCompactSpace

theorem haus_right (U : Level K) : T2Space (X U) := by
  rw [t2_iff_isClosed_diagonal, ← ((mk_open U).prodMap (mk_open U)).isQuotientMap.isClosed_preimage]
  have e : (Prod.map (mk U) (mk U)) ⁻¹' (Set.diagonal (X U)) =
      (fun a : G K × G K => a.1⁻¹ * a.2) ⁻¹' (rightGroup U : Set (G K)) := by
    ext a
    exact mk_eq_iff _ _ _
  rw [e]
  exact (closed_right U).preimage (continuous_fst.inv.mul continuous_snd)

structure Base (U : Level K) where
  test : NeatTest U
  proper : ProperlyDiscontinuousSMul (RationalGroup K) (X U)
  cones : ∀ L : Level K, L.val ≤ U.val → Cones (TopCat.of (X L))

def Base.geometry {U : Level K} (B : Base U) : Geometry U where
  test := B.test
  proper := B.proper
  lc L _ := lc_right L
  haus L _ := haus_right L
  cones := B.cones

open scoped TensorProduct
variable {U : Level K} {V : Type} [AddCommGroup V] [Module ℂ V]
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem Base.realization (π : Representation ℂ (Gf K) V)
    (s : ∀ x, ∃ L, x ∈ invariants π L) (B : Base U)
    (P : PaperData B.geometry.tower ((Tangent.arch K).action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  Tangent.realization π s B.geometry P
end JSP1038.Adelic
