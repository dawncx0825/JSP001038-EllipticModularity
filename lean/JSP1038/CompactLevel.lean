import JSP1038.IntegralPlace

/-! Integral matrices at every finite place. -/
noncomputable section
namespace JSP1038.FiniteTensor
open NumberField IsDedekindDomain Filter Topology
set_option maxHeartbeats 1800000
variable (K : Type) [Field K] [NumberField K]

abbrev Af := FiniteAdeleRing (𝓞 K) K
abbrev Mat := Matrix (Fin 2) (Fin 2) (Af K)
def whole : Set (Af K) := {x | ∀ v, x v ∈ v.adicCompletionIntegers K}

-- The structure map argument of CuspidalBasics/FiniteAdeles.lean, lines 70–80.
theorem whole_compact : IsCompact (whole K) := by
  have (v : Place K) : CompactSpace (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Integers.instCompactSpaceSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers v
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : Place K => v.adicCompletion K) (A := fun v => v.adicCompletionIntegers K)
    (𝓕 := cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

def matWhole : Submonoid (Mat K) where
  carrier := {m | ∀ i j, m i j ∈ whole K}
  one_mem' := by
    intro i j v
    rw [Matrix.one_apply]
    split
    · exact (v.adicCompletionIntegers K).one_mem
    · exact (v.adicCompletionIntegers K).zero_mem
  mul_mem' := by
    intro a b ha hb i j v
    change Congruence.component v ((a*b) i j) ∈ v.adicCompletionIntegers K
    rw [Matrix.mul_apply,map_sum]
    apply sum_mem
    intro k _
    rw [map_mul]
    exact mul_mem (ha i k v) (hb k j v)

theorem matWhole_compact : IsCompact (matWhole K : Set (Mat K)) := by
  let : CompactSpace (whole K) := isCompact_iff_compactSpace.mp (whole_compact K)
  let f : (Fin 2 → Fin 2 → whole K) → Mat K := fun m => Matrix.of fun i j => (m i j).val
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  have h : Set.range f = (matWhole K : Set (Mat K)) := by
    ext m
    constructor
    · rintro ⟨x,rfl⟩
      exact fun i j => (x i j).property
    · intro hm
      exact ⟨fun i j => ⟨m i j,hm i j⟩,rfl⟩
  rw [← h]
  exact isCompact_range hf

theorem mem_max (g : Gf K) :
    g ∈ (matWhole K).units ↔ ∀ v, integral v (atPlace v g) := by
  constructor
  · intro h v i j
    exact ⟨h.1 i j v,h.2 i j v⟩
  · intro h
    exact ⟨fun i j v => (h v i j).1,fun i j v => (h v i j).2⟩

def maximal : Level K := by
  have : T2Space (Af K) := T2Space.of_injective_continuous
    (f := fun (x : Af K) (v : Place K) => x v)
    (fun x y e => Subtype.ext e) (RestrictedProduct.continuous_coe
      (R := fun v : Place K => v.adicCompletion K) (A := fun v => v.adicCompletionIntegers K)
      (𝓕 := cofinite))
  have : T2Space (Mat K) := inferInstanceAs (T2Space (Fin 2 → Fin 2 → Af K))
  exact ⟨(matWhole K).units, (matWhole K).units.isOpen_of_mem_nhds
    (integral_nhds.mono fun g h => (mem_max K g).mpr h),
    Submonoid.units_isCompact (matWhole_compact K)⟩
end JSP1038.FiniteTensor
