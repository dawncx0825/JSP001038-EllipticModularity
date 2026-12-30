import Mathlib

noncomputable section
namespace JSP1038.Decay
open scoped Classical

structure Scale (I : Type) where
  t : I → ℝ
  lower : ∀ i, 1 ≤ t i

namespace Scale
variable {I : Type} (T : Scale I)
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

def grows (f : I → E) : Prop := ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ‖f i‖ ≤ C * (T.t i)^m

theorem positive (i) : 0 < T.t i := one_pos.trans_le (T.lower i)

theorem time : T.grows T.t :=
  ⟨1,1,one_pos,fun i => by rw [one_mul,pow_one,Real.norm_of_nonneg (T.positive i).le]⟩

theorem bounded {f : I → E} {B : ℝ} (a : ∀ i, ‖f i‖ ≤ B) : T.grows f :=
  ⟨0,|B|+1,by positivity,fun i => by rw [pow_zero,mul_one]; exact (a i).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem const (x : E) : T.grows (fun _ => x) := T.bounded (fun _ => le_rfl)

theorem compact {X : Type} [TopologicalSpace X] {A : Set X} (k : IsCompact A)
    (f : X → E) (a : ContinuousOn f A) {g : I → X} (b : ∀ i, g i ∈ A) :
    T.grows (fun i => f (g i)) := by
  obtain ⟨B,c⟩ := k.exists_bound_of_continuousOn a
  exact T.bounded fun i => c _ (b i)

variable {T} {f : I → E} {g : I → F}

theorem grows.mono (h : T.grows f) (a : ∀ i, ‖g i‖ ≤ ‖f i‖) : T.grows g := by
  obtain ⟨m,C,p,k⟩ := h
  exact ⟨m,C,p,fun i => (a i).trans (k i)⟩

theorem grows.sum_bound {r : I → G} (a : T.grows f) (b : T.grows g)
    (q : ∀ i, ‖r i‖ ≤ ‖f i‖ + ‖g i‖) : T.grows r := by
  obtain ⟨m,C,p,k⟩ := a
  obtain ⟨n,B,l,h⟩ := b
  refine ⟨m+n,C+B,by positivity,fun i => ?_⟩
  rw [add_mul]
  exact (q i).trans (add_le_add
    ((k i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (T.lower i) (by omega)) p.le))
    ((h i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (T.lower i) (by omega)) l.le)))

theorem grows.product_bound {r : I → G} (a : T.grows f) (b : T.grows g)
    (q : ∀ i, ‖r i‖ ≤ ‖f i‖ * ‖g i‖) : T.grows r := by
  obtain ⟨m,C,p,k⟩ := a
  obtain ⟨n,B,l,h⟩ := b
  refine ⟨m+n,C*B,by positivity,fun i => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact (q i).trans (mul_le_mul (k i) (h i) (norm_nonneg _) ((norm_nonneg _).trans (k i)))

theorem grows.add {u : I → E} (a : T.grows f) (b : T.grows u) :
    T.grows (fun i => f i + u i) := a.sum_bound b (fun _ => norm_add_le _ _)

theorem grows.prodMk (a : T.grows f) (b : T.grows g) :
    T.grows (fun i => (f i,g i)) := a.sum_bound b fun i => by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem grows.apply {A : I → E →L[ℝ] F} (a : T.grows A) (b : T.grows f) :
    T.grows (fun i => A i (f i)) := a.product_bound b fun i => (A i).le_opNorm _

theorem grows.comp {A : I → F →L[ℝ] G} {B : I → E →L[ℝ] F}
    (a : T.grows A) (b : T.grows B) : T.grows (fun i => (A i).comp (B i)) :=
  a.product_bound b fun i => (A i).opNorm_comp_le _

end Scale
end JSP1038.Decay
#print axioms JSP1038.Decay.Scale.grows.comp
#print axioms JSP1038.Decay.Scale.grows.apply
#print axioms JSP1038.Decay.Scale.grows.add
