import RealRead
import ArchTorus

/-! Recover the test functions from one vector at a complex place and the
two specified lowest frequencies at a real place. -/
noncomputable section
namespace JSP1038.Direct
open Matrix Tangent JSP1038.Compact
set_option maxHeartbeats 3200000

theorem Generates.scale {𝕜 : Type} [RCLike 𝕜] {S : Set (Functions 𝕜)} {f : Functions 𝕜}
    (h : Generates S f) {c : ℂ} (hc : c ≠ 0) : Generates S (c • f) :=
  fun U e => h U ((U.smul_mem_iff hc).mp e)

abbrev line : CW ≃ₗ[ℂ] ℂ := oneLine torus weight adjoint weights regular
def unitVector : CW := line.symm 1
theorem expand (x : CW) : line x • unitVector = x := by
  apply line.injective
  rw [map_smul,unitVector,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]

def complexTests {S : Set (Functions ℂ)} (f : Functions ℂ)
    (m : ∀ c : ℂ, c • f ∈ S) (gen : Generates S f) : Tests CW S where
  test := line.toLinearMap.smulRight f
  mem x := m (line x)
  cyclic x hx := gen.scale (show line x ≠ 0 from fun e => hx (line.injective (e.trans (map_zero line).symm)))

theorem complex_read {S : Set (Functions ℂ)} (f : Functions ℂ)
    (m : ∀ c : ℂ, c • f ∈ S) (gen : Generates S f)
    (a : SU) (k : SU → GL (Fin 2) ℂ)
    (hk : ∀ g, f (k g) = view a unitVector g) (x : CW) (g : SU) :
    (complexTests f m gen).test x (k g) = view a x g := by
  change line x * f (k g) = _
  rw [hk]
  exact (congrFun (map_smul (view a) (line x) unitVector).symm g).trans
    (congrFun (congrArg (view a) (expand x)) g)

theorem real_test_read {S : Set (Functions ℝ)} (A : Ladder S)
    (k : SO → GL (Fin 2) ℝ)
    (hp : ∀ g, A.wave false 0 (k g) = (rotation g 0 0 + Complex.I * rotation g 0 1)^2)
    (hn : ∀ g, A.wave true 0 (k g) = (rotation g 0 0 - Complex.I * rotation g 0 1)^2)
    (x : maps symmetric) (g : SO) :
    A.tests.test x (k g) = Probe.realEval x g := by
  change Ladder.mode Complex.I x * A.wave false 0 (k g) +
    Ladder.mode (-Complex.I) x * A.wave true 0 (k g) = _
  rw [hp,hn,real_read]

end JSP1038.Direct
#print axioms JSP1038.Direct.complexTests
#print axioms JSP1038.Direct.complex_read
#print axioms JSP1038.Direct.real_test_read
