import JSP1038.BaseChange

/-! The conclusion of the finite-level comparison, in the degree and in total
cohomology, and the reduction from the stronger multiplicity statement. -/
noncomputable section
namespace JSP1038
open scoped TensorProduct DirectSum
open NumberField.InfinitePlace
set_option maxHeartbeats 900000
variable {K : Type} [Field K] [NumberField K] {U L : Level K} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Gf K) V}

def targetAction (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Representation ℂ (Gf K) (Target K n) :=
  (commuteLimit K n).conjRingEquiv.toMonoidHom.comp (degreeAction K n)

theorem target_intertwine (g : Gf K) (x : Degree K n) :
    targetAction K n g (commuteLimit K n x) = commuteLimit K n (degreeAction K n g x) := by
  change commuteLimit K n (degreeAction K n g ((commuteLimit K n).symm (commuteLimit K n x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- This identifies the action with the actual pullback on rational singular
classes at any permitted pair of levels, including translations at bad primes. -/
theorem target_pullback (g : Gf K) (a : Fits U L g) (z : ℂ) (x : HQ U n) :
    targetAction K n g (z ⊗ₜ[ℚ] iQ U n x) =
      z ⊗ₜ[ℚ] iQ L n (hPull n (rightMap g a) x) := by
  have e : commuteLimit K n (includeAt U n (z ⊗ₜ[ℚ] x)) = z ⊗ₜ[ℚ] iQ U n x :=
    toTarget_at z x
  rw [← e,target_intertwine]
  change commuteLimit K n (actDegree n g (includeAt U n (z ⊗ₜ[ℚ] x))) = _
  rw [actDegree_at g a,changeLevel,LinearMap.baseChange_tmul]
  exact toTarget_at _ _

abbrev Total (K : Type) [Field K] [NumberField K] := ⨁ n : ℕ, Target K n
def totalAction (K : Type) [Field K] [NumberField K] :
    Representation ℂ (Gf K) (Total K) := Representation.directSum (targetAction K)

def Embeds {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (Gf K) V) (σ : Representation ℂ (Gf K) W) : Prop :=
  ∃ j : V →ₗ[ℂ] W, Function.Injective j ∧ ∀ g x, j (π g x) = σ g (j x)

theorem embeds_of_classes (D : LevelClasses π n) : Embeds π (targetAction K n) := by
  refine ⟨(commuteLimit K n).toLinearMap.comp D.linear,
    (commuteLimit K n).injective.comp D.injective, fun g x => ?_⟩
  change commuteLimit K n (D.linear (π g x)) = targetAction K n g (commuteLimit K n (D.linear x))
  rw [D.equivariant,target_intertwine]

theorem include_degree (e : Embeds π (targetAction K n)) : Embeds π (totalAction K) := by
  obtain ⟨j,hj,he⟩ := e
  let i := DirectSum.lof ℂ ℕ (Target K) n
  have hi : Function.Injective i := by
    intro x y h
    simpa [i] using congrArg (DirectSum.component ℂ ℕ (Target K) n) h
  refine ⟨i.comp j,hi.comp hj,fun g x => ?_⟩
  simp only [LinearMap.comp_apply,he,i,totalAction,Representation.directSum_apply,
    DirectSum.lmap_lof]

theorem total_of_classes (D : LevelClasses π n) : Embeds π (totalAction K) :=
  include_degree (embeds_of_classes D)

abbrev Copies (π : Representation ℂ (Gf K) V) :=
  Representation.directSum (fun _ : Fin (2 ^ nrRealPlaces K) => π)

theorem single_of_copies (h : Embeds (Copies π) (targetAction K n)) :
    Embeds π (totalAction K) := by
  obtain ⟨j,hj,he⟩ := include_degree h
  let I := Fin (2 ^ nrRealPlaces K)
  let a : I := ⟨0,by positivity⟩
  let i := DirectSum.lof ℂ I (fun _ => V) a
  have hi : Function.Injective i := by
    intro x y h
    simpa [i] using congrArg (DirectSum.component ℂ I (fun _ => V) a) h
  refine ⟨j.comp i,hj.comp hi,fun g x => ?_⟩
  change j (i (π g x)) = totalAction K g (j (i x))
  rw [← he]
  exact congrArg j (DirectSum.lmap_lof (fun _ : I => π g) a x).symm

/-- The multiplicity version in the paper implies the requested single copy.
The comparison producing D is a remaining hypothesis. -/
theorem paper_to_total (D : LevelClasses (Copies π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) := by
  exact ⟨embeds_of_classes D,single_of_copies (embeds_of_classes D)⟩
end JSP1038
