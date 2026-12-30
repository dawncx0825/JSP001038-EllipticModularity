import CompactRestriction
import CyclicTests

/-! Transport the action on a standard series through a subquotient
and Flath's tensor map. Equations are only asserted on the series. -/
noncomputable section
namespace JSP1038.Direct
open Matrix PiTensorProduct AutomorphicRepresentation Filter Realization.Model
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5200000
abbrev Operator (𝕜 : Type) [RCLike 𝕜] := UnitaryMatrices 2 𝕜 ⊕ Matrix (Fin 2) (Fin 2) 𝕜
variable {𝕜 : Type} [RCLike 𝕜] {L : IrreducibleGKModule 𝕜 2}
variable {S : Set (Functions 𝕜)}

theorem extend_series (T : Functions 𝕜 →ₗ[ℂ] Functions 𝕜)
    (h : ∀ f ∈ S, T f ∈ L.Q ∧ ∀ o, T (act (.id _) o f) - act (.id _) o (T f) ∈ L.N) :
    ∃ J : Functions 𝕜 →ₗ[ℂ] (L.Q ⧸ L.N.submoduleOf L.Q),
      (∀ f (hf : T f ∈ L.Q), J f = (L.N.submoduleOf L.Q).mkQ ⟨T f,hf⟩) ∧
      ∀ f ∈ S, ∀ o : Operator 𝕜, ∃ a b : L.Q, b.val = act (.id _) o a.val ∧
        J f = (L.N.submoduleOf L.Q).mkQ a ∧
        J (act (.id _) o f) = (L.N.submoduleOf L.Q).mkQ b := by
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective L.Q.subtype
    (LinearMap.ker_eq_bot.mpr L.Q.subtype_injective)
  let J := (L.N.submoduleOf L.Q).mkQ.comp (P.comp T)
  have hj (f : Functions 𝕜) (hf : T f ∈ L.Q) :
      J f = (L.N.submoduleOf L.Q).mkQ ⟨T f,hf⟩ :=
    congrArg (L.N.submoduleOf L.Q).mkQ (LinearMap.congr_fun hP ⟨T f,hf⟩)
  refine ⟨J,hj,fun f hf o => ?_⟩
  obtain ⟨q,k⟩ := h f hf
  have b : act (.id _) o (T f) ∈ L.Q := by
    cases o with
    | inl g => exact (L.irr.2.1 _ q).1 g.val g.property
    | inr X => exact (L.irr.2.1 _ q).2 X
  have c := (L.Q.sub_mem_iff_left b).mp (L.irr.2.2.1.le (k o))
  refine ⟨⟨_,q⟩,⟨_,b⟩,rfl,hj _ q,?_⟩
  rw [hj _ c,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (k o)

variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} (M : Realization.Model r π ψ)

def insert (y : ∀ p, M.c.V p) (w : Place K) (u : M.c.V w) :=
  M.T (tprod ℂ (Function.update y w u))

theorem real_transfer (w : RealPlace K) (y : ∀ p, M.c.V p)
    (hy : ∀ᶠ p in cofinite, y p = M.e p) (o : Operator ℝ)
    (a b : (M.c.re w).Q) (e : b.val = act (.id _) o a.val) :
    insert M y (.inr (.inl w)) (Submodule.mkQ ((M.c.re w).N.submoduleOf _) b) =
      act (realPlaceEmbedding₂ w) o
        (insert M y (.inr (.inl w)) (Submodule.mkQ ((M.c.re w).N.submoduleOf _) a)) := by
  have h := M.prod.real w o a b y hy e
  rwa [M.cusp.2.1,Submodule.mem_bot,sub_eq_zero] at h

theorem complex_transfer (w : ComplexPlace K) (y : ∀ p, M.c.V p)
    (hy : ∀ᶠ p in cofinite, y p = M.e p) (o : Operator ℂ)
    (a b : (M.c.co w).Q) (e : b.val = act (.id _) o a.val) :
    insert M y (.inr (.inr w)) (Submodule.mkQ ((M.c.co w).N.submoduleOf _) b) =
      act (complexPlaceAdelicEmbedding w) o
        (insert M y (.inr (.inr w)) (Submodule.mkQ ((M.c.co w).N.submoduleOf _) a)) := by
  have h := M.prod.complex w o a b y hy e
  rwa [M.cusp.2.1,Submodule.mem_bot,sub_eq_zero] at h

end JSP1038.Direct
#print axioms JSP1038.Direct.extend_series
#print axioms JSP1038.Direct.real_transfer
#print axioms JSP1038.Direct.complex_transfer
