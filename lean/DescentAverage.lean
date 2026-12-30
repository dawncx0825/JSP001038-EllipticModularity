import DescentBoundary

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}

def Covariant (ρ : Representation ℂ Γ V) (F : Rows Γ p V) : Prop :=
  ∀ g t, F (fun i => g * t i) = ρ g (F t)

theorem Covariant.sub {F H : Rows Γ p V} (e : Covariant ρ F) (h : Covariant ρ H) :
    Covariant ρ (F - H) := by
  intro g t
  simp only [Pi.sub_apply,e g t,h g t,map_sub]

theorem Covariant.map {F : Rows Γ p V} (e : Covariant ρ F)
    (u : V →ₗ[ℂ] W) (h : ∀ g x, u (ρ g x) = σ g (u x)) : Covariant σ (u ∘ F) := by
  intro g t
  simp only [Function.comp_apply,e g t,h]

theorem Covariant.next {F : Rows Γ p V} (h : Covariant ρ F) : Covariant ρ (boundary F) := by
  intro g t
  simp only [boundary,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h g (t ∘ i.succAbove))

def shrink (m : (Γ → V) →+ V) (F : Rows Γ (p+1) V) : Rows Γ p V :=
  fun t => m fun g => insertFirst g F t

theorem Covariant.shrink {F : Rows Γ (p+1) V} (h : Covariant ρ F)
    (m : (Γ → V) →+ V)
    (e : ∀ f g, m (fun a => ρ g (f (g⁻¹ * a))) = ρ g (m f)) :
    Covariant ρ (Descent.shrink m F) := by
  intro g t
  rw [Descent.shrink,Descent.shrink,← e]
  apply congrArg m
  funext a
  rw [insertFirst,insertFirst,← h]
  apply congrArg F
  funext i
  cases i using Fin.cases <;> simp

omit [Group Γ] in
theorem homotopy (m : (Γ → V) →+ V) (e : ∀ v, m (fun _ => v) = v)
    (F : Rows Γ (p+1) V) :
    F - boundary (shrink m F) = shrink m (boundary F) := by
  funext t
  have comm : boundary (shrink m F) t = m (fun g => boundary (insertFirst g F) t) := by
    let a (i : Fin (p+1)) (g : Γ) := (-1 : ℤ)^i.val • insertFirst g F (t ∘ i.succAbove)
    have h : (fun g => boundary (insertFirst g F) t) = ∑ i, a i := by
      funext g
      simp only [Finset.sum_apply,a,boundary,← Int.cast_smul_eq_zsmul ℂ,
        Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [h,map_sum,boundary]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = m ((-1 : ℤ)^i.val • (fun g => insertFirst g F (t ∘ i.succAbove)))
    rw [map_zsmul,← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl
  rw [Pi.sub_apply,comm,shrink]
  conv_lhs => lhs; rw [← e (F t)]
  rw [← map_sub]
  exact congrArg m (funext fun g => (boundary_cons g F t).symm)

end JSP1038.Descent
#print axioms JSP1038.Descent.Covariant.next
#print axioms JSP1038.Descent.Covariant.shrink
#print axioms JSP1038.Descent.homotopy
