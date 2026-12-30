import AdjointDifferential
noncomputable section
namespace JSP1038.Flat.Triangle
open NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) {n : ℕ}

def familyD (u : Family w n) : Family w (n+1) := fun e => (domain w).d n (u e)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.familyD
