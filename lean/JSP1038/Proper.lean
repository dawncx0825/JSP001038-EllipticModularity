import JSP1038.Discrete

/-! Proper discontinuity for arbitrary signature. For the common
positive scale either the right multiplier or its inverse is bounded. -/
noncomputable section
namespace JSP1038.Adelic
open Matrix NumberField Topology
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K] {U : Level K}

theorem lift_compact {S : Set (X U)} (hs : IsCompact S) :
    ∃ C : Set (G K), IsCompact C ∧ S ⊆ mk U '' C := by
  let := lc_group U
  choose C hc hn using fun x : G K => exists_compact_mem_nhds x
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover (fun x => mk U '' interior (C x))
    (fun _ => (mk_open U).isOpenMap _ isOpen_interior) (by
      intro y _
      obtain ⟨x,rfl⟩ := (mk_open U).surjective y
      exact Set.mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hn x),rfl⟩)
  refine ⟨⋃ x ∈ t, C x, t.isCompact_biUnion (fun x _ => hc x), ?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact ⟨z,Set.mem_iUnion₂.mpr ⟨x,hx,interior_subset hz⟩,rfl⟩

def boundedMatrices : Set Tangent.Mat := {x | ∀ i j, ‖x i j‖ ≤ 1}

theorem compact_matrices : IsCompact boundedMatrices := by
  have h : IsCompact {x : Fin 2 → Fin 2 → ℂ |
      ∀ i j, x i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  change IsCompact {x : Fin 2 → Fin 2 → ℂ | ∀ i j, ‖x i j‖ ≤ 1}
  simpa only [Metric.mem_closedBall,dist_zero_right] using h

theorem gram_bound (A : Tangent.Mat) (r : ℝ)
    (e : Aᴴ * A = (r ^ 2 : ℂ) • (1 : Tangent.Mat)) (h : ‖A.det‖ ≤ 1) :
    A ∈ boundedMatrices := by
  rw [gram_det A r e] at h
  intro i j
  have a := congrArg (fun m : Tangent.Mat => m j j) e
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
    Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at a
  rw [mul_comm ((starRingEnd ℂ) (A 0 j)),mul_comm ((starRingEnd ℂ) (A 1 j)),
    Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at a
  have s : ‖A 0 j‖ ^ 2 + ‖A 1 j‖ ^ 2 = r^2 := by exact_mod_cast a
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
    nlinarith [sq_nonneg ‖A 0 j‖,sq_nonneg ‖A 1 j‖]

def bounds (U : Level K) : Set (Full K) :=
  (Units.val '' (U.val : Set (Gf K))) ×ˢ {t | ∀ w, t w ∈ boundedMatrices}

theorem compact_bounds (U : Level K) : IsCompact (bounds U) :=
  (U.property.2.image Units.continuous_val).prod (isCompact_pi_infinite fun _ => compact_matrices)

theorem bounded_of_det {b : G K} (h : b ∈ rightGroup U) (w : InfinitePlace K)
    (e : ‖(evalArch w b.2).det‖ ≤ 1) : full b ∈ bounds U := by
  refine ⟨⟨b.1,h.1,rfl⟩,fun v => ?_⟩
  obtain ⟨r,_,a⟩ := h.2
  apply gram_bound (evalArch v b.2) r (a v).1
  rwa [gram_det (evalArch v b.2) r (a v).1,← gram_det (evalArch w b.2) r (a w).1]

theorem either_bound {b : G K} (h : b ∈ rightGroup U) :
    full b ∈ bounds U ∨ full b⁻¹ ∈ bounds U := by
  let w : InfinitePlace K := Classical.arbitrary _
  rcases le_or_gt ‖(evalArch w b.2).det‖ 1 with e|e
  · exact Or.inl (bounded_of_det h w e)
  right
  apply bounded_of_det ((rightGroup U).inv_mem h) w
  change ‖(evalArch w b.2⁻¹).det‖ ≤ 1
  have he : ‖(evalArch w b.2).det‖ * ‖(evalArch w b.2⁻¹).det‖ = 1 := by
    rw [← norm_mul,← det_mul,← map_mul,mul_inv_cancel,map_one,det_one,norm_one]
  nlinarith [norm_nonneg (evalArch w b.2⁻¹).det]

open scoped Pointwise
theorem diag_inv (g : RationalGroup K) : diagonal g⁻¹ = (diagonal g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← diag_mul,inv_mul_cancel,diag_one]

theorem proper (U : Level K) : ProperlyDiscontinuousSMul (RationalGroup K) (X U) := by
  constructor
  intro S T hS hT
  obtain ⟨C,hc,sub⟩ := lift_compact (hS.union hT)
  let W := (full '' C) * bounds U * (full '' C⁻¹)
  have hw : IsCompact W :=
    ((hc.image full_cont).mul (compact_bounds U)).mul (hc.inv.image full_cont)
  have fin := finite_diag hw
  apply (fin.union (fin.image Inv.inv)).subset
  rintro g ⟨_,⟨s,hs,rfl⟩,ht⟩
  obtain ⟨x,hx,rfl⟩ := sub (Or.inl hs)
  obtain ⟨y,hy,e⟩ := sub (Or.inr ht)
  change mk U y = mk U (diagonal g * x) at e
  rw [mk_eq_iff] at e
  let b := y⁻¹ * (diagonal g * x)
  have h : diagonal g = y * b * x⁻¹ := by
    unfold b; rw [mul_inv_cancel_left,mul_inv_cancel_right]
  rcases either_bound e with a|a
  · left
    change full (diagonal g) ∈ W
    rw [h,map_mul,map_mul]
    exact ⟨_,⟨_,⟨y,hy,rfl⟩,_,a,rfl⟩,_,⟨x⁻¹,by simpa using hx,rfl⟩,rfl⟩
  · right
    refine ⟨g⁻¹,?_,inv_inv g⟩
    change full (diagonal g⁻¹) ∈ W
    rw [diag_inv,h,_root_.mul_inv_rev,inv_inv,_root_.mul_inv_rev,← mul_assoc,map_mul,map_mul]
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,_,a,rfl⟩,_,⟨y⁻¹,by simpa using hy,rfl⟩,rfl⟩

theorem actual_cover (U : Level K) {L : Level K} (h : L.val ≤ (shrink U).val) :
    IsQuotientCoveringMap (p L) (RationalGroup K) := by
  let := lc_right L
  let := haus_right L
  let := proper L
  let := free_of_test (U := L) (fun a x ha hx => shrink_neat U a x ha (h hx)) (proper L)
  exact (quotient L).isQuotientCoveringMap_of_properlyDiscontinuousSMul fibers

def domain (U : Level K) (C : ∀ L : Level K, L.val ≤ U.val → Cones (TopCat.of (X L))) :
    Domain U where
  proper := proper U
  cones := C

open scoped TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V]
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem of_cones (π : Representation ℂ (Gf K) V)
    (s : ∀ x, ∃ L, x ∈ invariants π L)
    (C : ∀ L : Level K, L.val ≤ U.val → Cones (TopCat.of (X L)))
    (P : PaperData (domain U C).base.geometry.tower ((Tangent.arch K).action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  (domain U C).realization π s P
end JSP1038.Adelic
