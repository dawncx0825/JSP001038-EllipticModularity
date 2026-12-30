import FlatComposition

noncomputable section
namespace JSP1038.Flat.Domain.Change
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {C : Domain E}

theorem pull_interchange (A B T : Change C)
    (h : ∀ x, B.f (T.f x) = T.f (A.f x)) (a : C.forms n) :
    T.pull n (B.pull n a) = A.pull n (T.pull n a) := by
  let R : Change C :=
    { f := B.f ∘ T.f
      maps := B.maps.comp T.maps
      sm := fun x hx => (B.sm _ (T.maps hx)).comp x (T.sm x hx) }
  rw [T.pull_mul B R (fun _ _ => rfl),A.pull_mul T R (fun x _ => h x)]

end JSP1038.Flat.Domain.Change
#print axioms JSP1038.Flat.Domain.Change.pull_interchange
