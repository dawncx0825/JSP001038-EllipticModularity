import CyclicTests
import Probe

/-! Real place: the two lowest modes generate both ladders. The only
analytic inputs here are the Fourier description and the generator identities. -/
noncomputable section
namespace JSP1038.Direct
open AutomorphicRepresentation MainClauses.ArithmeticGeometry.FlathDecomposition
open Matrix Tangent JSP1038.Compact
set_option maxHeartbeats 3800000
abbrev RealOp := (UnitaryMatrices 2 ℝ) ⊕ Matrix (Fin 2) (Fin 2) ℝ

structure Ladder (S : Set (Functions ℝ)) where
  wave : Bool → ℕ → Functions ℝ
  mem : ∀ i n, wave i n ∈ S
  sum : ∀ a b : ℂ, a • wave false 0 + b • wave true 0 ∈ S
  span : S ⊆ Submodule.span ℂ (Set.range fun p : Bool × ℕ => wave p.1 p.2)
  rotation : UnitaryMatrices 2 ℝ
  phase : Bool → ℂ
  distinct : phase false ≠ phase true
  rotate : ∀ i, rt rotation.val (wave i 0) = phase i • wave i 0
  reflection : UnitaryMatrices 2 ℝ
  sign : ℂ
  nz : sign ≠ 0
  reflect : ∀ i, rt reflection.val (wave i 0) = sign • wave (!i) 0
  step : ∀ i n, act (.id _) (.inr (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ)) (wave i n) =
    ((n : ℂ)+2) • wave i (n+1) - (n : ℂ) • wave i (n-1)

variable {S : Set (Functions ℝ)}
namespace Ladder
variable (A : Ladder S)

theorem up (U : Submodule ℂ (Functions ℝ))
    (st : ∀ g ∈ S, g ∈ U → ∀ o : RealOp, act (.id _) o g ∈ U)
    (i : Bool) (h : A.wave i 0 ∈ U) (n : ℕ) : A.wave i n ∈ U := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h
    | succ n =>
      have v := st _ (A.mem i n) (ih n (by omega)) (.inr !![1,0;0,-1])
      rw [A.step] at v
      have y := U.smul_mem (n : ℂ) (ih (n-1) (by omega))
      exact (U.smul_mem_iff (show (n : ℂ)+2 ≠ 0 by exact_mod_cast (show n+2 ≠ 0 by omega))).mp
        ((U.sub_mem_iff_left y).mp v)

theorem generate (a b : ℂ) (ne : a ≠ 0 ∨ b ≠ 0) :
    Generates S (a • A.wave false 0 + b • A.wave true 0) := by
  intro U h st
  have swap (i : Bool) (hi : A.wave i 0 ∈ U) : A.wave (!i) 0 ∈ U := by
    have t : rt A.reflection.val (A.wave i 0) ∈ U :=
      st _ (A.mem i 0) hi (.inl A.reflection)
    rw [A.reflect] at t
    exact (U.smul_mem_iff A.nz).mp t
  have h0 : A.wave false 0 ∈ U := by
    by_cases ha : a = 0
    · have hb := ne.resolve_left (not_not.mpr ha)
      rw [ha,zero_smul,zero_add] at h
      exact swap true ((U.smul_mem_iff hb).mp h)
    have t : a • rt A.rotation.val (A.wave false 0) +
        b • rt A.rotation.val (A.wave true 0) ∈ U :=
      st _ (A.sum a b) h (.inl A.rotation)
    rw [A.rotate,A.rotate] at t
    have e := U.sub_mem t (U.smul_mem (A.phase true) h)
    rw [smul_add,smul_comm b (A.phase true),add_sub_add_right_eq_sub,
      smul_comm (A.phase true) a,← smul_sub,← sub_smul] at e
    exact (U.smul_mem_iff (sub_ne_zero.mpr A.distinct)).mp ((U.smul_mem_iff ha).mp e)
  have le : Submodule.span ℂ (Set.range fun p : Bool × ℕ => A.wave p.1 p.2) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    apply A.up U st i _ n
    cases i
    · exact h0
    · exact swap false h0
  exact fun _ hx => le (A.span hx)

def mode (s : ℂ) : maps symmetric →ₗ[ℂ] ℂ where
  toFun f := ((twoLines symmetric f) false + s * (twoLines symmetric f) true) / 2
  map_add' := by intros; simp only [map_add,Pi.add_apply]; ring
  map_smul' := by intros; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem modes (f : maps symmetric) (h : f ≠ 0) :
    mode Complex.I f ≠ 0 ∨ mode (-Complex.I) f ≠ 0 := by
  by_contra! e
  have x := e.1
  have y := e.2
  let v := twoLines symmetric f
  change (v false + Complex.I * v true) / 2 = 0 at x
  change (v false + -Complex.I * v true) / 2 = 0 at y
  apply h
  apply (twoLines symmetric).injective
  rw [map_zero]
  change v = 0
  funext i
  cases i
  · change v false = 0
    linear_combination x + y
  · change v true = 0
    apply (mul_eq_zero.mp (show Complex.I * v true = 0 by
      linear_combination x - y)).resolve_left Complex.I_ne_zero

def tests (A : Ladder S) : Tests (maps symmetric) S where
  test := (mode Complex.I).smulRight (A.wave false 0) +
    (mode (-Complex.I)).smulRight (A.wave true 0)
  mem _ := A.sum _ _
  cyclic f h := A.generate _ _ (modes f h)

end Ladder
end JSP1038.Direct
#print axioms JSP1038.Direct.Ladder.generate
#print axioms JSP1038.Direct.Ladder.tests
