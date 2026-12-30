import JSP1038.Exterior

/-! Relative differential on the whole exterior space with coefficients in M.
We write q for the NEGATIVE of the adjoint. No boundedness of the derived
operators or Hilbert completion of the compact-finite vectors is assumed. -/
noncomputable section
namespace JSP1038.Cartan
open Matrix Exterior
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
variable {I J M : Type} [Fintype I] [LinearOrder I] [Fintype J]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
abbrev F (I M : Type) := Finset I → M
abbrev Mat (I : Type) := Matrix (Finset I) (Finset I) ℂ

def mat (A : Mat I) : Module.End ℂ (F I M) where
  toFun x S := ∑ T, A S T • x T
  map_add' x y := by funext S; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext S
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun T _ => smul_comm _ _ _

def op (L : Module.End ℂ M) : Module.End ℂ (F I M) where
  toFun x S := L (x S)
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp

omit [LinearOrder I] in
theorem mat_apply (A : Mat I) (x : F I M) (S : Finset I) :
    mat A x S = ∑ T, A S T • x T := rfl

omit [LinearOrder I] in
theorem prod (A B : Mat I) (x : F I M) : mat A (mat B x) = mat (A * B) x := by
  funext S
  simp only [mat_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]

omit [LinearOrder I] in
theorem commute (L : Module.End ℂ M) (A : Mat I) (x : F I M) :
    op L (mat A x) = mat A (op L x) := by
  funext S
  change L (mat A x S) = _
  simp only [mat_apply,map_sum,map_smul]
  rfl

theorem clifford (i j : I) (x : F I M) :
    mat (eps ℂ i) (mat (eps ℂ j)ᵀ x) + mat (eps ℂ j)ᵀ (mat (eps ℂ i) x) =
      if i = j then x else 0 := by
  rw [prod,prod]
  have he : ∀ A B : Mat I, mat A x + mat B x = mat (A+B) x := by
    intro A B
    funext S
    simp [mat_apply,add_smul,Finset.sum_add_distrib]
  rw [he,eps_iota']
  split <;> funext S <;> simp [mat_apply,Matrix.one_apply,ite_smul]

structure Frame (I J M : Type) [Fintype J] [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  X : I → Module.End ℂ M
  A : J → Module.End ℂ M
  c : J → I → I → ℂ
  skew : ∀ i x y, ⟪X i x,y⟫_ℂ = -⟪x,X i y⟫_ℂ
  bracket : ∀ i j x, X i (X j x) - X j (X i x) = ∑ a, c a i j • A a x

namespace Frame
variable (B : Frame I J M)

def d (x : F I M) : F I M := ∑ i, mat (eps ℂ i) (op (B.X i) x)
def q (x : F I M) : F I M := ∑ j, mat (eps ℂ j)ᵀ (op (B.X j) x)

def rot (a : J) (x : F I M) : F I M :=
  ∑ i, ∑ j, B.c a i j • mat (eps ℂ i) (mat (eps ℂ j)ᵀ x)

def Basic (x : F I M) : Prop := ∀ a, B.rot a x = -op (B.A a) x

def omega (x : F I M) : F I M :=
  (∑ i, op (B.X i) (op (B.X i) x)) - ∑ a, op (B.A a) (op (B.A a) x)

omit [LinearOrder I] [Fintype I] in
theorem bracket' (i j : I) (x : F I M) :
    op (B.X i) (op (B.X j) x) - op (B.X j) (op (B.X i) x) =
      ∑ a, B.c a i j • op (B.A a) x := by
  funext S
  simpa only [Finset.sum_apply,Pi.smul_apply] using! B.bracket i j (x S)

theorem term (i j : I) (x : F I M) :
    mat (eps ℂ i) (mat (eps ℂ j)ᵀ (op (B.X i) (op (B.X j) x))) +
    mat (eps ℂ j)ᵀ (mat (eps ℂ i) (op (B.X j) (op (B.X i) x))) =
    (if i = j then op (B.X i) (op (B.X i) x) else 0) +
    ∑ a, B.c a i j • op (B.A a) (mat (eps ℂ i) (mat (eps ℂ j)ᵀ x)) := by
  rw [sub_eq_iff_eq_add.mp (B.bracket' i j x),map_add,map_add,add_assoc,clifford,add_comm]
  congr 1
  · split
    · subst j; rfl
    · rfl
  simp only [map_sum,map_smul,commute]

theorem kuga {x : F I M} (hx : B.Basic x) : B.d (B.q x) + B.q (B.d x) = B.omega x := by
  unfold d q
  simp only [map_sum,commute]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, B.term]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold omega
  rw [sub_eq_add_neg]
  congr 1
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg (op (I := I) (B.A a)) (hx a)
  simpa only [rot,map_sum,map_smul,map_neg] using h


def pair (x y : F I M) := ∑ S, ⟪x S,y S⟫_ℂ

theorem adjoint (x y : F I M) : pair (B.d x) y = -pair x (B.q y) := by
  unfold d q pair
  simp only [Finset.sum_apply,sum_inner,inner_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  conv_rhs => enter [2,S]; rw [← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mat_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.transpose_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => ?_
  change starRingEnd ℂ (eps ℂ i S T) * ⟪B.X i (x T), y S⟫_ℂ =
    -(eps ℂ i S T * ⟪x T, B.X i (y S)⟫_ℂ)
  rw [B.skew,mul_neg]
  simp [eps_apply,apply_ite (starRingEnd ℂ)]

omit [LinearOrder I] in
theorem swap (x y : F I M) : starRingEnd ℂ (pair x y) = pair y x := by
  simp [pair, inner_conj_symm]

omit [LinearOrder I] in
theorem real_pair (x : F I M) : (pair x x).re = ∑ S, ‖x S‖ ^ 2 := by
  simp [pair,Complex.re_sum,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

omit [LinearOrder I] in
theorem positive (x : F I M) : 0 ≤ (pair x x).re := by
  rw [real_pair]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [LinearOrder I] in
theorem definite {x : F I M} (h : (pair x x).re = 0) : x = 0 := by
  rw [real_pair] at h
  funext S
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => sq_nonneg ‖x T‖)).mp h S
    (Finset.mem_univ S)
  simpa using e

theorem harmonic {x : F I M} (hx : B.Basic x) (hz : B.omega x = 0) :
    B.d x = 0 ∧ B.q x = 0 := by
  have h1 := B.adjoint (B.q x) x
  have h2 := congrArg (starRingEnd ℂ) (B.adjoint x (B.d x))
  rw [swap,map_neg,swap] at h2
  have h3 : pair (B.d (B.q x)) x + pair (B.q (B.d x)) x = 0 := by
    have e := congrArg (fun y => pair y x) ((B.kuga hx).trans hz)
    simpa [pair,inner_add_left,Finset.sum_add_distrib] using e
  have h4 := congrArg Neg.neg h2
  rw [neg_neg] at h4
  rw [h1,← h4,← neg_add,neg_eq_zero] at h3
  have hr := congrArg Complex.re h3
  rw [Complex.add_re,Complex.zero_re] at hr
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (positive (B.q x)) (positive (B.d x))).mp hr
  exact ⟨definite b,definite a⟩
end Frame
end JSP1038.Cartan
