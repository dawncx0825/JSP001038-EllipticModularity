import DecayTransfer
import ArchChart
import SiegelArch

noncomputable section
namespace JSP1038.Decay
open AutomorphicRepComparison AutomorphicRepresentationsGL NumberField
open RankinSelbergTheory (IsSmoothBoundedCuspidal)
open scoped Classical
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K]

open RankinSelbergTheory Realization.Model
open RamanujanSelberg.AdelicModelIsomorphism
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂)

open LocalHarmonicAnalysis.FlathNumberField (ideleToAdele φK)

theorem row_zero (g : RamanujanSelberg.GK K 2) (i : Fin 2) :
    act (rv (![1,0] : Fin 2 → K)) g i = adelicMatrixHom₂ g 0 i := by
  simp [act,Matrix.vecMul,dotProduct,Fin.sum_univ_two,rv]

theorem row_min (g : RamanujanSelberg.GK K 2) (h : g.2 = 1) :
    mv g ≤ ‖fun i => (adelicMatrixHom₂ g 0 i).1‖ := by
  have k : (![1,0] : Fin 2 → K) ≠ 0 := fun e => by
    simpa using congrFun e 0
  have e : act (rv (![1,0] : Fin 2 → K)) (scA 1 * g) =
      fun i => adelicMatrixHom₂ g 0 i := by
    rw [act_sc_mul,show ideleToAdele (1 : IdeleGroup₃ K) = 1 from rfl,one_smul]
    exact funext (row_zero g)
  have l : Lev 1 (act (rv (![1,0] : Fin 2 → K)) (scA 1 * g)) := by
    rw [e]
    intro i
    change (↑(1 : ℕ) : FiniteAdeles₄ K) * g.2.val 0 i ∈ IntegralFiniteAdeles₃ K
    rw [h,Nat.cast_one,one_mul,Units.val_one,Matrix.one_apply]
    split
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  have m := mv_le (g := g) k (I1 K).one_mem l
  rw [e] at m
  exact m

end JSP1038.Decay
#print axioms JSP1038.Decay.row_zero
#print axioms JSP1038.Decay.row_min
