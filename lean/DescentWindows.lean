import DescentAverage
import JSP1038.Resolution

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

open JSP1038LocalDeRham.KernelRepresentationShift
variable (R : AcyclicResolution₂ ℂ Γ)

abbrev Column (n p : ℕ) := Rows Γ p (R.X n : Type)
abbrev deriv (n : ℕ) := (R.d n).hom.toLinearMap

structure Windows where
  vanish : ∀ n p, Submodule ℂ (Column R n p)
  empty : ∀ n, vanish n 0 = ⊥
  vertical : ∀ {n p} {F : Column R n p}, F ∈ vanish n p →
    deriv R n ∘ F ∈ vanish (n+1) p
  avg : ∀ n, (Γ → (R.X n : Type)) →+ (R.X n : Type)
  equiv : ∀ n f g, avg n (fun a => (R.X n).ρ g (f (g⁻¹ * a))) = (R.X n).ρ g (avg n f)
  constant : ∀ n v, avg n (fun _ => v) = v
  restrict : ∀ {n p} {F : Column R n (p+1)}, F ∈ vanish n (p+1) →
    shrink (avg n) F ∈ vanish n p

variable {R} (S : Windows R)
def Controls (n p : ℕ) (F : Column R n p) : Prop :=
  match n with
  | 0 => F ∈ S.vanish 0 p
  | k+1 => ∃ P : Column R k p, Covariant (R.X k).ρ P ∧
      boundary P ∈ S.vanish k (p+1) ∧ F - deriv R k ∘ P ∈ S.vanish (k+1) p

def FiniteTests : Prop :=
  ∀ p, ∃ (J : Type) (_ : Finite J) (q : Column R 0 (p+1) →ₗ[ℂ] (J → ℂ)),
    ∀ F, Covariant (R.X 0).ρ F → (∀ t, deriv R 0 (F t) = 0) →
      q F = 0 → F ∈ S.vanish 0 (p+1)

end JSP1038.Descent
#print axioms JSP1038.Descent.Controls
#print axioms JSP1038.Descent.FiniteTests
