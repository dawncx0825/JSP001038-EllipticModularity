import DescentDetection
import JSP1038.Betti

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

open JSP1038LocalDeRham.KernelRepresentationShift
variable {R : AcyclicResolution₂ ℂ Γ} (S : Windows R)

theorem finite_cohomology (a : FiniteTests S) (n : ℕ) :
    FiniteDimensional ℂ (groupCohomology R.M n) := by
  let Z := (R.X n).ρ.invariants ⊓ LinearMap.ker (deriv R n)
  have ok (x : Z) : R.IsClosedInvariant₂ n (Z.subtype x) := x.property
  let f := classMap R Z.subtype ok
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨v,hv,h⟩ := cl_surj n R x
    exact ⟨⟨v,hv⟩,h⟩
  obtain ⟨J,hJ,q,hq⟩ := detect S a Z.subtype ok
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  apply FiniteDimensional.of_injective (q.comp g)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact (DFunLike.congr_fun hg x).symm.trans (hq (g x) hx)

end JSP1038.Descent
#print axioms JSP1038.Descent.finite_cohomology
