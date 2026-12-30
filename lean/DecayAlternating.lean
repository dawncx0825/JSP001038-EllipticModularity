import DecayGrowth

noncomputable section
namespace JSP1038.Decay.Scale
open scoped Classical
variable {I : Type} {T : Scale I}
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {J : Type}

theorem grows.sum {a : J → I → E} (h : ∀ j, T.grows (a j)) (A : Finset J) :
    T.grows (fun i => ∑ j ∈ A, a j i) := by
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using T.const (0 : E)
  | @insert j A k p =>
    simp only [Finset.sum_insert k]
    exact (h j).add p

theorem grows.prod {a : J → I → ℝ} (h : ∀ j, T.grows (a j)) (A : Finset J) :
    T.grows (fun i => ∏ j ∈ A, a j i) := by
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using T.const (1 : ℝ)
  | @insert j A k p =>
    simp only [Finset.prod_insert k]
    exact (h j).product_bound p fun _ => (norm_mul _ _).le

variable [Fintype J]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem grows.alt {u : I → E [⋀^J]→L[ℝ] F} {a : I → J → E}
    (h : T.grows u) (k : ∀ j, T.grows fun i => a i j) :
    T.grows (fun i => u i (a i)) := by
  have q (j) : T.grows (fun i => ‖a i j‖) := (k j).mono fun _ => (norm_norm _).le
  refine h.product_bound (grows.prod q Finset.univ) (fun i => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]
  exact (u i).le_opNorm _

theorem grows.alt_jet {u : I → G → E [⋀^J]→L[ℝ] F} {a : I → J → G → E} {z d : I → G}
    (p : ∀ i, DifferentiableAt ℝ (u i) (z i))
    (q : ∀ i j, DifferentiableAt ℝ (a i j) (z i))
    (h : T.grows fun i => u i (z i))
    (l : T.grows fun i => fderiv ℝ (u i) (z i) (d i))
    (k : ∀ j, T.grows fun i => a i j (z i))
    (m : ∀ j, T.grows fun i => fderiv ℝ (a i j) (z i) (d i)) :
    T.grows fun i => fderiv ℝ (fun x => u i x (fun j => a i j x)) (z i) (d i) := by
  simp only [fun i => fderiv_continuousAlternatingMap_apply_apply (p i) (q i) (d i)]
  refine grows.add (l.alt (a := fun i j => a i j (z i)) k) ?_
  refine grows.sum (a := fun j i => u i (z i)
    (Function.update (fun r => a i r (z i)) j (fderiv ℝ (a i j) (z i) (d i)))) ?_ Finset.univ
  intro j
  refine h.alt (a := fun i =>
    Function.update (fun r => a i r (z i)) j (fderiv ℝ (a i j) (z i) (d i))) ?_
  intro r
  by_cases e : r = j
  · subst r; simpa only [Function.update_self] using m j
  · simpa only [Function.update_of_ne e] using k r

end JSP1038.Decay.Scale
#print axioms JSP1038.Decay.Scale.grows.alt_jet
