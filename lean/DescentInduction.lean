import DescentPrimitives
import DescentCorrection

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

open JSP1038LocalDeRham.KernelRepresentationShift
variable {R : AcyclicResolution₂ ℂ Γ} (S : Windows R)

variable {I : Type} [AddCommGroup I] [Module ℂ I]

theorem descent (a : FiniteTests S) (n p : ℕ) (F : I →ₗ[ℂ] Column R n (p+1))
    (h : ∀ x, Covariant (R.X n).ρ (F x)) (e : ∀ x, boundary (F x) = 0)
    (k : ∀ x t, deriv R n (F x t) = 0) :
    ∃ (J : Type) (_ : Finite J) (q : I →ₗ[ℂ] (J → ℂ)),
      ∀ x, q x = 0 → Controls S n (p+1) (F x) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨J,hJ,q,b⟩ := a p
    exact ⟨J,hJ,q.comp F,fun x hx => b _ (h x) (k x) hx⟩
  | succ n ih =>
    obtain ⟨P,hP,hF⟩ := primitives (deriv R n) (deriv_equiv R n) F h
      (fun x t => R.ex n _ (k x t))
    have z (x : I) (t : Tuples Γ (p+2)) : deriv R n (faces P x t) = 0 := by
      have b := boundary_map (deriv R n) (P x)
      rw [hF,e] at b
      exact congrFun b.symm t
    obtain ⟨J,hJ,q,b⟩ := ih (p+1) (faces P) (fun x => (hP x).next)
      (fun x => square (P x)) z
    refine ⟨J,hJ,q,fun x hx => ?_⟩
    rw [← hF]
    exact correct S (hP x) (b x hx)

end JSP1038.Descent
#print axioms JSP1038.Descent.descent
