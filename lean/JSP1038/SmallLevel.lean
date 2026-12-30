import JSP1038.RightTopology
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! A torsion exclusion level for every number field. Work at one finite
place and make the radius smaller than the norm of every rational prime. -/
noncomputable section
namespace JSP1038.Congruence
open Matrix IsUltrametricDist
set_option maxHeartbeats 2000000
variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem int_bound (a : ℤ) : ‖(a : F)‖ ≤ 1 := by
  have h : ∀ n : ℕ, ‖(n : F)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (norm_add_le_max _ _).trans (max_le ih (norm_one.le))
  cases a with
  | ofNat n => simpa using h n
  | negSucc n =>
    rw [Int.cast_negSucc, norm_neg]
    simpa using h (n+1)

theorem radius (F : Type) [NormedField F] [IsUltrametricDist F] [CharZero F] :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ p : ℕ, Nat.Prime p → c ≤ ‖(p : F)‖ := by
  by_cases h : ∃ p : ℕ, Nat.Prime p ∧ ‖(p : F)‖ < 1
  · obtain ⟨p,hp,lt⟩ := h
    refine ⟨‖(p : F)‖,norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero),lt.le,fun q hq => ?_⟩
    by_contra! e
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by rintro rfl; exact lt_irrefl _ e)
    have g := congrArg (fun z : ℤ => (z : F)) (Nat.gcd_eq_gcd_ab p q)
    simp only [hpq.gcd_eq_one,Nat.cast_one,Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast] at g
    have b (n : ℕ) (m : ℤ) : ‖(n : F) * m‖ ≤ ‖(n : F)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (int_bound _)
    have bad := (norm_add_le_max _ _).trans_lt (max_lt
      ((b p (Nat.gcdA p q)).trans_lt lt) ((b q (Nat.gcdB p q)).trans_lt (e.trans lt)))
    rw [← g,norm_one] at bad
    exact lt_irrefl _ bad
  · exact ⟨1,one_pos,le_rfl,fun p hp => le_of_not_gt fun e => h ⟨p,hp,e⟩⟩

abbrev M (F : Type) := Matrix (Fin 2) (Fin 2) F
def Small (c : ℝ) (x : M F) := ∀ i j, ‖x i j‖ < c

variable {c : ℝ} {x y : M F}

theorem Small.add (h : Small c x) (k : Small c y) : Small c (x+y) :=
  fun i j => (norm_add_le_max _ _).trans_lt (max_lt (h i j) (k i j))

theorem Small.mul (h : Small c x) (k : Small c y) (b : c ≤ 1) : Small c (x*y) := by
  intro i j
  have a (l : Fin 2) : ‖x i l * y l j‖ < c := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((k l j).le.trans b)).trans_lt (h i l)
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact (norm_add_le_max _ _).trans_lt (max_lt (a _) (a _))

theorem close_mul (b : c ≤ 1) (h : Small c (x-1)) (k : Small c (y-1)) :
    Small c (x*y-1) := by
  have e : x*y-1 = (x-1)*(y-1) + (x-1) + (y-1) := by
    rw [sub_mul,mul_sub,one_mul,mul_one]; abel
  rw [e]
  exact ((h.mul k b).add h).add k

theorem close_pow (a : 0 < c) (b : c ≤ 1) (h : Small c (x-1)) (n : ℕ) :
    Small c (x^n-1) := by
  induction n with
  | zero => intro i j; simpa using a
  | succ n ih => rw [pow_succ]; exact close_mul b ih h

theorem close_sum (a : 0 < c) (b : c ≤ 1) (h : Small c (x-1)) (n : ℕ) :
    Small c ((∑ i ∈ Finset.range n, x^i) - (n : F) • (1 : M F)) := by
  induction n with
  | zero => intro i j; simpa using a
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_smul,one_smul,add_sub_add_comm]
    exact ih.add (close_pow a b h _)

theorem det_ne (a : 0 < c) {z : F} (hz : c ≤ ‖z‖)
    (h : Small c (x - z • (1 : M F))) : x.det ≠ 0 := by
  have d (i : Fin 2) : c ≤ ‖x i i‖ := by
    have e : ‖x i i - z‖ < c := by simpa using h i i
    by_contra! f
    have g := (norm_add_le_max (x i i) (-(x i i - z))).trans_lt
      (max_lt f (by rwa [norm_neg]))
    rw [← sub_eq_add_neg, sub_sub_cancel] at g
    exact (not_lt.mpr hz) g
  have s : ‖x 0 1‖ < c := by simpa using h 0 1
  have t : ‖x 1 0‖ < c := by simpa using h 1 0
  rw [det_fin_two,sub_ne_zero]
  intro e
  have eq := congrArg norm e
  rw [norm_mul,norm_mul] at eq
  have lt : ‖x 0 1‖ * ‖x 1 0‖ < c*c :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos s.le t (norm_nonneg _) a
  exact (lt.trans_le (mul_le_mul (d 0) (d 1) a.le (norm_nonneg _))).ne eq.symm

theorem prime_trivial (a : 0 < c) (b : c ≤ 1) (h : Small c (x-1))
    (p : ℕ) (hp : c ≤ ‖(p : F)‖) (e : x^p = 1) : x = 1 := by
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_ne a hp (close_sum a b h p)))
  apply sub_eq_zero.mp
  apply unit.mul_left_cancel
  rw [geom_sum_mul,e,sub_self,mul_zero]

section
variable {H : Type} [Group H] (m : H →* M F)
def ball (a : 0 < c) (b : c ≤ 1) : Subgroup H where
  carrier := {x | Small c (m x - 1) ∧ Small c (m x⁻¹ - 1)}
  one_mem' := by
    constructor <;> intro i j <;> simpa using a
  mul_mem' := by
    intro x y hx hy
    change Small c (m (x*y)-1) ∧ Small c (m (x*y)⁻¹-1)
    rw [_root_.mul_inv_rev,map_mul,map_mul]
    exact ⟨close_mul b hx.1 hy.1,close_mul b hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨hx.2,by rw [inv_inv]; exact hx.1⟩

theorem ball_open [TopologicalSpace H] [IsTopologicalGroup H] (cont : Continuous m)
    (a : 0 < c) (b : c ≤ 1) : IsOpen (ball m a b : Set H) := by
  have e : IsOpen {x : H | Small c (m x - 1)} := by
    unfold Small
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt (((cont.sub continuous_const).matrix_elem i j).norm) continuous_const
  exact e.inter (e.preimage continuous_inv)

theorem finite_ball (a : 0 < c) (b : c ≤ 1)
    (l : ∀ p : ℕ, Nat.Prime p → c ≤ ‖(p : F)‖)
    (x : H) (h : x ∈ ball m a b) (t : IsOfFinOrder x) : m x = 1 := by
  obtain ⟨n,hn,he⟩ := t.exists_pow_eq_one
  have triv : ∀ n : ℕ, 0 < n → (m x)^n = 1 → m x = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro pos e
      by_cases eq : k = 1
      · rwa [eq,pow_one] at e
      obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd eq
      obtain ⟨r,rfl⟩ := d
      have pp : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at pos)
      apply ih r (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pp) pp
      apply prime_trivial a b (close_pow a b h.1 r) p (l p hp)
      rwa [← pow_mul,Nat.mul_comm r p]
  exact triv n hn (by rw [← map_pow,he,map_one])
end

open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]
variable (v : HeightOneSpectrum (𝓞 K))

def component : FiniteAdeleRing (𝓞 K) K →+* v.adicCompletion K where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem component_cont : Continuous (component v) :=
  RestrictedProduct.continuous_eval (R := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K)
    (A := fun w => w.adicCompletionIntegers K) (𝓕 := Filter.cofinite) v

def localMatrix : Gf K →* M (v.adicCompletion K) :=
  (component v).mapMatrix.toMonoidHom.comp (Units.coeHom _)

theorem local_cont : Continuous (localMatrix v) :=
  Units.continuous_val.matrix_map (component_cont v)

theorem faithful (g : RationalGroup K) (e : localMatrix v (diagonal g).1 = 1) : g = 1 := by
  apply Units.ext
  ext i j
  apply (FinitePlace.embedding v).injective
  change FinitePlace.embedding v (g.val i j) = FinitePlace.embedding v ((1 : M K) i j)
  have h := congrArg (fun A : M (v.adicCompletion K) => A i j) e
  change FinitePlace.embedding v (g.val i j) = (1 : M (v.adicCompletion K)) i j at h
  simpa [Matrix.one_apply] using h

theorem neat (U : Level K) : ∃ L : Level K, L.val ≤ U.val ∧ Adelic.NeatTest L := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (𝓞 K)
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨I,hI.isPrime,Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K)⟩
  let : CharZero (w.adicCompletion K) :=
    charZero_of_injective_ringHom (FinitePlace.embedding w).injective
  obtain ⟨d,a,b,l⟩ := radius (w.adicCompletion K)
  let J := ball (localMatrix w) a b
  have ho : IsOpen (J : Set (Gf K)) := ball_open _ (local_cont w) a b
  let L : Level K := ⟨U.val ⊓ J,U.property.1.inter ho,
    U.property.2.inter_right (J.isClosed_of_isOpen ho)⟩
  refine ⟨L,inf_le_left,fun g x t hx => faithful w g ?_⟩
  let D : RationalGroup K →* Gf K :=
    { toFun := fun y => (diagonal y).1
      map_one' := map_one _
      map_mul' := fun _ _ => map_mul _ _ _ }
  have h : IsOfFinOrder (x⁻¹ * D g * x) := by
    obtain ⟨n,hn,e⟩ := t.exists_pow_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n,hn,?_⟩
    have he : (MulAut.conj x⁻¹ (D g))^n = 1 := by
      rw [← map_pow,← map_pow,e,map_one,map_one]
    simpa [MulAut.conj_apply] using he
  have e := finite_ball (localMatrix w) a b l _ hx.2 h
  have e' := congrArg (fun z => localMatrix w x * z * localMatrix w x⁻¹) e
  change localMatrix w (D g) = _
  simp only [← map_mul, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left,map_one] at e'
  exact e'
end JSP1038.Congruence

namespace JSP1038.Adelic
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def shrink (U : Level K) : Level K := (Congruence.neat U).choose

theorem shrink_le (U : Level K) : (shrink U).val ≤ U.val :=
  (Congruence.neat U).choose_spec.1

theorem shrink_neat (U : Level K) : NeatTest (shrink U) :=
  (Congruence.neat U).choose_spec.2

structure Domain (U : Level K) where
  proper : ProperlyDiscontinuousSMul (RationalGroup K) (X U)
  cones : ∀ L : Level K, L.val ≤ U.val → Cones (TopCat.of (X L))

variable {U : Level K}
def Domain.base (D : Domain U) : Base (shrink U) where
  test := shrink_neat U
  proper := finer (shrink_le U) D.proper
  cones L h := D.cones L (h.trans (shrink_le U))

open scoped TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V]
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem Domain.realization (π : Representation ℂ (Gf K) V)
    (s : ∀ x, ∃ L, x ∈ invariants π L) (D : Domain U)
    (P : PaperData D.base.geometry.tower ((Tangent.arch K).action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  D.base.realization π s P
end
end JSP1038.Adelic
