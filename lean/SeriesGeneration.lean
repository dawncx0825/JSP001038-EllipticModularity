import RealDiscrete
import ComplexRead
import Functoriality.Statements.ArchimedeanParameters.LocalComparison
import Functoriality.Statements.RealGroups.PrincipalSeries.FourierCoefficientsGL2
import Functoriality.Statements.RealGroups.PrincipalSeries.ComplexMaximalSubmodule

noncomputable section
namespace JSP1038.Direct.Series
open Matrix ArchimedeanLanglandsParameter
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.E RankinSelbergTheory.UnitaryExponents
open InducedModule.DiscreteSeriesFourierCoeff InducedModule.LocalUniqueMaximal
open InducedModule.PrincipalSeriesFinGen InducedModule.QuotientMapComposite
set_option maxHeartbeats 6200000

open ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary
open MainClauses.ArithmeticGeometry.FlathDecomposition

/-- Restrict an ambient stable subspace to the standard module. -/
theorem stable {𝕜 : Type} [RCLike 𝕜] (P U : Submodule ℂ (Functions 𝕜))
    (gk : IsGK P) (s : ∀ f ∈ P, f ∈ U → ∀ o, act (.id _) o f ∈ U) :
    IsGK (P ⊓ U) := by
  intro f hf
  obtain ⟨a,b,c,d⟩ := gk f hf.1
  refine ⟨a,b,fun k hk => ⟨c k hk,?_⟩,fun X => ⟨d X,?_⟩⟩
  · have t : k.val ∈ unitaryGroup (Fin 2) 𝕜 :=
      mem_unitaryGroup_iff'.mpr (mem_unitaryMaximalCompact.mp hk)
    exact s f hf.1 hf.2 (.inl ⟨k,t⟩)
  · exact s f hf.1 hf.2 (.inr X)

def pos : Adj 2 := ⟨0,1,rfl⟩
def exponent : Fin 2 → ℂ := ![0,-1]
abbrev moduleR (e : Fin 2 → ℕ) := PD e exponent {pos} (fun _ => 1)

theorem good {e : Fin 2 → ℕ} (h : e 0 % 2 = e 1 % 2) :
    Good e exponent {pos} (fun _ => 1) := by
  rintro q rfl
  change (0 : ℂ) - -1 = (↑(1 : ℕ) : ℂ) ∧ Odd (1 + (e 0 + e 1))
  refine ⟨by norm_num,⟨(e 0 + e 1)/2,?_⟩⟩
  omega

theorem real_mem {e : Fin 2 → ℕ} (h : e 0 % 2 = e 1 % 2) (f : Functions ℝ) :
    f ∈ moduleR e ↔
      f ∈ principalSeries (fun a => realQuasiCharacter (e a) (![0,-1] a)) ∧
      DiscreteSeriesBlockCondition 0 1 1 f := by
  rw [mem_PD_iff (good h),principalSeries_models_eq]
  simp only [Set.mem_singleton_iff,forall_eq]
  refine and_congr Iff.rfl ?_
  unfold Four DiscreteSeriesBlockCondition
  simp only [pos,Nat.cast_one]
  exact forall_congr' fun r =>
    imp_congr (forall_congr' fun θ => rot_iff (a := (0 : Fin 2)) (b := 1)
      (by decide) θ (r θ)) Iff.rfl

theorem real_gen {e : Fin 2 → ℕ} (h : e 0 % 2 = e 1 % 2)
    {f : Functions ℝ} (hf : f ∈ moduleR e) (ne : f ≠ 0) :
    Generates (moduleR e : Set _) f := by
  intro U hu st
  have gk := stable _ U (isGK_PD (good h)) st
  have eq : moduleR e ⊓ U = moduleR e :=
    eq_discreteSubmodule_of_isGK_of_ne_zero (p := pos) (good h) rfl
      inf_le_left gk (f := f) ⟨hf,hu⟩ ne
  exact show moduleR e ≤ U from inf_eq_left.mp eq

abbrev par (l : Fin 2 → ℤ) := fun i => (l i,(-1/2 : ℂ))
abbrev moduleC (l : Fin 2 → ℤ) := ComplexPrincipalSeries (par l)

theorem complex_eq (l : Fin 2 → ℤ) :
    principalSeries (fun i => complexQuasiCharacter (l i) (-1/2)) = (moduleC l : Set _) := by
  rw [principalSeries_models_eq]
  rfl

theorem integral (l : Fin 2 → ℤ) (f : Functions ℂ) :
    LanglandsIntertwiningIntegralAtOne (par l) f =
      ∫ _ : OppositeRadicalPosition (par l) → ℂ, f 1 := by
  have a (Y : OppositeRadicalPosition (par l) → ℂ) :
      lowerUnipotentOfRadical (par l) Y = 1 := by
    have z : nMQ (par l) Y = 0 := by
      ext i j
      simp [nMQ]
    unfold lowerUnipotentOfRadical
    split
    · apply Units.ext
      change 1 + nMQ (par l) Y = (1 : Tangent.Mat)
      rw [z,add_zero]
    · rfl
  simp only [LanglandsIntertwiningIntegralAtOne,a]

theorem complex_gen (l : Fin 2 → ℤ) {f : Functions ℂ}
    (hf : f ∈ moduleC l) (k : GL (Fin 2) ℂ) (hk : k ∈ UnitaryMaximalCompact ℂ (Fin 2))
    (ne : f k ≠ 0) : Generates (moduleC l : Set _) f := by
  intro U hu st
  have gk := stable _ U (gkP (par l)) st
  let N := moduleC l ⊓ U
  have le : N ≤ moduleC l := inf_le_left
  by_cases eq : N = moduleC l
  · exact show moduleC l ≤ U from inf_eq_left.mp eq
  have lt := lt_of_le_of_ne le eq
  have an : Antitone fun i => ((par l) i).2.re := fun _ _ _ => le_rfl
  let v := SymplecticTransfer.rt k f
  have hv : v ∈ N := (gk f ⟨hf,hu⟩).2.2.1 k hk
  have kill := intertwiningVanishesOnNoncyclic₂ 2 (par l) an v (ctP (le hv))
    (le hv).2.2 (kill_of lt gk hv)
  obtain ⟨φ,_,hn⟩ := RankinSelbergTheory.UnitaryQuotientLemmas.nzQ 2 (par l) an
  rw [integral,MeasureTheory.integral_const] at kill hn
  have vn : v 1 ≠ 0 := by simpa [v,SymplecticTransfer.rt] using ne
  exact False.elim (hn (by rw [(smul_eq_zero.mp kill).resolve_right vn,zero_smul]))

end JSP1038.Direct.Series
#print axioms JSP1038.Direct.Series.real_gen
#print axioms JSP1038.Direct.Series.complex_gen
