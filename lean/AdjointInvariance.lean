import JSP1038.GradedSections
import AdjointOrbit
noncomputable section
namespace JSP1038.Flat.Triangle
open NumberField Adelic Adelic.Sections
open scoped Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) {U : Level K}
variable {n : ℕ} (f : (archComplex w).Total U)

theorem values_left {B : Type} (a : B → Ambient K) (s : Fin n → B)
    (γ : RationalGroup K) (x : G K) :
    values w ((archComplex w).evaluate n f (diagonal γ * x).1) a s (diagonal γ * x).2 =
      values w ((archComplex w).evaluate n f x.1) a s x.2 := by
  have p := pull w γ⁻¹ ((archComplex w).evaluate n f (diagonal γ * x).1) x.2
  rw [inv_inv] at p
  have q := congrArg (fun u : sectionRep U ((archComplex w).X n) => u.val x.1)
    ((f n).property γ⁻¹)
  change (coords w).rho n γ⁻¹ ((archComplex w).evaluate n f
    ((diagonal γ⁻¹⁻¹).1 * x.1)) = (archComplex w).evaluate n f x.1 at q
  rw [inv_inv] at q
  rw [Prod.fst_mul,q] at p
  exact congrArg (fun F : Coeff (Space w) n => F (fun i => projectTangent w (a (s i)))) p.symm

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.values_left
