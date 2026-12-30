import DecaySlice
import AxisWeight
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

open Direct AutomorphicRepresentation InfinitePlace.Completion
open MainClauses.ArithmeticGeometry.FlathDecomposition

def coefficient (φ : AdelicFunction K 2) (x : Gi K) := scaleArch x * φ (toSlice x).val

variable {ρ : Rep K 2} {φ : AdelicFunction K 2}

theorem diff_real (h : φ ∈ ρ.V) (w : Rv K) (i : Bool) :
    ∃ ψ ∈ ρ.V, ∀ x : Gi K, HasDerivAt (fun t => coefficient φ (x*coordR w i t))
      (coefficient ψ x) 0 := by
  refine ⟨RamanujanSelberg.lie (realPlaceEmbedding₂ w) (RealVector.axis i) φ,
    ((ρ.irr.2.1 _ h).1 w.val).1 (ringEquivRealOfIsReal w.property) _,fun x => ?_⟩
  simp only [coefficient,map_mul scaleArch,coordR_weight,mul_one,slice_product]
  have q := (along_real (ρ.aut _ h) (toSlice x).val w i 0).hasDerivAt
  simp only [coordR,single_value] at q ⊢
  exact q.const_mul _

theorem diff_complex (h : φ ∈ ρ.V) (w : Cv K) (i : Fin 3) :
    ∃ ψ ∈ ρ.V, ∀ x : Gi K, HasDerivAt (fun t => coefficient φ (x*coordC w i t))
      (coefficient ψ x) 0 := by
  refine ⟨RamanujanSelberg.lie (complexPlaceAdelicEmbedding w) (ComplexVector.axis i) φ,
    ((ρ.irr.2.1 _ h).1 w.val).2 (ringEquivComplexOfIsComplex w.property)
      (isometry_extensionEmbedding w.val).continuous _,fun x => ?_⟩
  simp only [coefficient,map_mul scaleArch,coordC_weight,mul_one,slice_product]
  have q := (along_complex (ρ.aut _ h) (toSlice x).val w i 0).hasDerivAt
  simp only [coordC,single_value] at q ⊢
  exact q.const_mul _

end JSP1038.Decay
#print axioms JSP1038.Decay.diff_real
#print axioms JSP1038.Decay.diff_complex
