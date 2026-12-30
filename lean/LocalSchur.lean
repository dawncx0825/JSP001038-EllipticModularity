import JSP1038.FiniteTensor
import Mathlib.RepresentationTheory.Irreducible

noncomputable section
namespace JSP1038.FiniteTensor
open Flath Multi Function Filter PiTensorProduct Topology NumberField IsDedekindDomain Congruence
open scoped Classical TensorProduct
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] [NumberField K]

theorem local_second (v : Place K) : SecondCountableTopology (GroupAt v) := by
  let : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let : TopologicalSpace.SeparableSpace (v.adicCompletion K) :=
    ⟨_, Set.countable_range _, v.denseRange_algebraMap K⟩
  let : SecondCountableTopology (v.adicCompletion K) :=
    UniformSpace.secondCountable_of_separable _
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → v.adicCompletion K))
  let : SecondCountableTopology (MulOpposite (Matrix (Fin 2) (Fin 2) (v.adicCompletion K))) :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
theorem local_simple (π : Representation ℂ G V) (h : π.IsIrreducible) : Simple π := by
  let : IsSimpleOrder (Subrepresentation π) := h
  constructor
  · by_contra! hn
    exact bot_ne_top (α := Subrepresentation π)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · intro U hU
    let S : Subrepresentation π := ⟨U,hU⟩
    exact (IsSimpleOrder.eq_bot_or_eq_top S).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

theorem local_schur [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    (π : Representation ℂ G V) (h : Simple π) (sm : ∀ x, ∀ᶠ g in 𝓝 1, π g x = x) :
    Schur π := by
  let := h.1
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let s := Set.range fun g => π g x
  have all : Submodule.span ℂ s = ⊤ := by
    apply (h.2 _ ?_).resolve_left
    · intro e
      have a : π 1 x ∈ Submodule.span ℂ s := Submodule.subset_span ⟨1,rfl⟩
      rw [e,map_one] at a
      exact hx a
    · intro g y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k,rfl⟩ := hz
        exact Submodule.subset_span ⟨g*k,by dsimp; rw [map_mul]; rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
      | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
  obtain ⟨D,c,d⟩ := TopologicalSpace.exists_countable_dense G
  have cs : s.Countable := by
    apply (c.image (fun g => π g x)).mono
    rintro _ ⟨g,rfl⟩
    have a : ∀ᶠ u in 𝓝 g, π u x = π g x := by
      have t : Tendsto (fun u => g⁻¹ * u) (𝓝 g) (𝓝 1) := by
        simpa using (show Continuous (fun u : G => g⁻¹ * u) from continuous_const.mul continuous_id).tendsto g
      filter_upwards [t.eventually (sm x)] with u hu
      have e := congrArg (π g) hu
      rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at e
    obtain ⟨u,hu,hd⟩ := d.inter_nhds_nonempty a
    exact ⟨u,hu,hd⟩
  apply dixmier G V π h
  have q := rank_span_le (R := ℂ) s
  rw [all,rank_top] at q
  let := cs.to_subtype
  exact q.trans (Cardinal.mk_le_aleph0)

end JSP1038.FiniteTensor
#print axioms JSP1038.FiniteTensor.local_schur
#print axioms JSP1038.FiniteTensor.local_second
