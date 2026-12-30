import Results.AllFields.RestrictedTensorProducts.Statement

/-! A cyclic vector in a standard module survives every nonzero quotient map.
Here the target is gln's actual subquotient Q/N. No unitarity is assumed. -/
noncomputable section
namespace JSP1038.Direct
open Matrix AutomorphicRepresentation MainClauses.ArithmeticGeometry.FlathDecomposition
set_option maxHeartbeats 3200000
variable {𝕜 : Type} [RCLike 𝕜] {D : Type} [AddCommGroup D] [Module ℂ D]

abbrev Functions (𝕜 : Type) [RCLike 𝕜] := GL (Fin 2) 𝕜 → ℂ

/-- Local generation is needed only from nonzero test vectors. The rule
uses the Lie action solely on vectors known to belong to the series. -/
def Generates (S : Set (Functions 𝕜)) (f : Functions 𝕜) : Prop :=
  ∀ U : Submodule ℂ (Functions 𝕜), f ∈ U →
    (∀ g ∈ S, g ∈ U → ∀ o, act (.id _) o g ∈ U) → S ⊆ U

structure Tests (D : Type) [AddCommGroup D] [Module ℂ D] (S : Set (Functions 𝕜)) where
  test : D →ₗ[ℂ] Functions 𝕜
  mem : ∀ d, test d ∈ S
  cyclic : ∀ d, d ≠ 0 → Generates S (test d)

variable {S : Set (Functions 𝕜)} {L : IrreducibleGKModule 𝕜 2}

theorem survives (T : Functions 𝕜 →ₗ[ℂ] Functions 𝕜)
    (hne : ∃ g ∈ S, T g ∉ L.N)
    (he : ∀ g ∈ S, ∀ o, T (act (.id _) o g) - act (.id _) o (T g) ∈ L.N)
    {f : Functions 𝕜} (hf : Generates S f) : T f ∉ L.N := by
  intro h
  obtain ⟨g,hg,neg⟩ := hne
  apply neg
  apply hf (L.N.comap T) h _ hg
  intro x hx hx' o
  have hy : act (.id _) o (T x) ∈ L.N := by
    cases o with
    | inl k => exact (L.irr.1 _ hx').1 k.val k.property
    | inr X => exact (L.irr.1 _ hx').2 X
  exact (L.N.sub_mem_iff_left hy).mp (he x hx o)

theorem quotient_test (t : Tests D S)
    (h : HasNonzeroGKModuleMap (.id _) L.N L.Q ⊥ S) :
    ∃ j : D →ₗ[ℂ] (L.Q ⧸ L.N.submoduleOf L.Q), Function.Injective j ∧
      ∃ T : Functions 𝕜 →ₗ[ℂ] Functions 𝕜, ∀ d, ∃ p : T (t.test d) ∈ L.Q,
        j d = (L.N.submoduleOf L.Q).mkQ ⟨T (t.test d),p⟩ := by
  obtain ⟨T,hn,_,he⟩ := h
  let i := (T.comp t.test).codRestrict L.Q (fun d => (he _ (t.mem d)).1)
  refine ⟨(L.N.submoduleOf L.Q).mkQ.comp i,?_,T,fun d => ⟨(he _ (t.mem d)).1,rfl⟩⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  by_contra n
  apply survives (L := L) T hn (fun g hg => (he g hg).2) (t.cyclic d n)
  change i d ∈ L.N.submoduleOf L.Q
  exact (Submodule.Quotient.mk_eq_zero (L.N.submoduleOf L.Q)).mp hd

end JSP1038.Direct
#print axioms JSP1038.Direct.survives
#print axioms JSP1038.Direct.quotient_test
