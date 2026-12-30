import DirectCore
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Main

noncomputable section
namespace JSP1038.Direct
open Matrix MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity (IsTate)
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K]

theorem tate_irred (E : Curve K) (he : integralEnd E)
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ))
    (hr : IsTate (abelian E) ρ) : IsIrreducible (dual ρ) :=
  isTate_dual_irreducible AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings
    E he (by decide) ρ hr

end JSP1038.Direct
#print axioms JSP1038.Direct.tate_irred
