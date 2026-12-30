import DescentAverage

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}

omit [Group Γ] in
theorem section_of_range (u : V →ₗ[ℂ] W) :
    ∃ b : W →ₗ[ℂ] V, ∀ x ∈ LinearMap.range u, u (b x) = x := by
  obtain ⟨g,h⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨b,e⟩ := g.exists_extend
  refine ⟨b,fun x hx => ?_⟩
  let y : LinearMap.range u := ⟨x,hx⟩
  have k : b x = g y := DFunLike.congr_fun e y
  rw [k]
  exact congrArg Subtype.val (DFunLike.congr_fun h y)

variable {I : Type} [AddCommGroup I] [Module ℂ I]

def faces (F : I →ₗ[ℂ] Rows Γ p V) : I →ₗ[ℂ] Rows Γ (p+1) V where
  toFun x := boundary (F x)
  map_add' x y := by
    funext t
    simp only [boundary,map_add,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp only [boundary,map_smul,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem primitives (u : V →ₗ[ℂ] W) (hu : ∀ g x, u (ρ g x) = σ g (u x))
    (F : I →ₗ[ℂ] Rows Γ (p+1) W) (e : ∀ x, Covariant σ (F x))
    (r : ∀ x t, F x t ∈ LinearMap.range u) :
    ∃ P : I →ₗ[ℂ] Rows Γ (p+1) V, (∀ x, Covariant ρ (P x)) ∧
      ∀ x, u ∘ P x = F x := by
  obtain ⟨b,hb⟩ := section_of_range u
  let P : I →ₗ[ℂ] Rows Γ (p+1) V := LinearMap.pi fun t =>
    (ρ (t 0)).comp (b.comp ((σ (t 0)⁻¹).comp ((LinearMap.proj t).comp F)))
  refine ⟨P,?_,?_⟩
  · intro x g t
    change ρ (g * t 0) (b (σ (g * t 0)⁻¹ (F x (fun i => g * t i)))) =
      ρ g (ρ (t 0) (b (σ (t 0)⁻¹ (F x t))))
    rw [e x g t,mul_inv_rev,map_mul,map_mul,Module.End.mul_apply,
      Module.End.mul_apply,← Module.End.mul_apply (σ g⁻¹),← map_mul,
      inv_mul_cancel,map_one,Module.End.one_apply]
  · intro x
    funext t
    change u (ρ (t 0) (b (σ (t 0)⁻¹ (F x t)))) = F x t
    have k : σ (t 0)⁻¹ (F x t) ∈ LinearMap.range u := by
      rw [← e x]
      exact r _ _
    rw [hu,hb _ k,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

end JSP1038.Descent
#print axioms JSP1038.Descent.section_of_range
#print axioms JSP1038.Descent.primitives
