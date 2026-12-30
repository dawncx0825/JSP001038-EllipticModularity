import JSP1038.SmallLevel
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! Finiteness of the intersection of a compact set of adelic matrices
with rational matrices. All embeddings share the same rational element. -/
noncomputable section
namespace JSP1038.Adelic
open NumberField IsDedekindDomain Matrix Topology
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K]

abbrev AF (K : Type) [Field K] [NumberField K] := FiniteAdeleRing (𝓞 K) K
abbrev Ambient (K : Type) [Field K] [NumberField K] := AF K × (InfinitePlace K → ℂ)
def rational (x : K) : Ambient K := (algebraMap K _ x, fun w => w.embedding x)

theorem separate {x : K}
    (hf : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (algebraMap K (AF K) x) v ∈ v.adicCompletionIntegers K)
    (hi : ∀ w : InfinitePlace K, w x < 1) : x = 0 := by
  classical
  by_contra hx
  have h : ∀ w : FinitePlace K, w x ≤ 1 := by
    intro w
    rw [← FinitePlace.norm_embedding_eq, Valued.toNormedField.norm_le_one_iff]
    exact hf w.maximalIdeal
  have hf' : (∏ᶠ w : FinitePlace K, w x) ≤ 1 := by
    have e : (Function.mulSupport fun w : FinitePlace K => w x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := e.toFinset) (by rw [Set.Finite.coe_toFinset])]
    exact Finset.prod_le_one₀ (fun i _ => i.val.nonneg _) (fun i _ => h i)
  have b (w : InfinitePlace K) : w x ^ w.mult < 1 :=
    pow_lt_one₀ (w.val.nonneg _) (hi w) InfinitePlace.mult_pos.ne'
  have hi' : (∏ w : InfinitePlace K, w x ^ w.mult) < 1 := by
    let u : InfinitePlace K := Classical.arbitrary _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg (u.val.nonneg _) _)
      (Finset.prod_le_one₀ (fun i _ => pow_nonneg (i.val.nonneg _) _) (fun i _ => (b i).le))) (b u)
  exact (ne_of_lt ((mul_le_of_le_one_right
    (Finset.prod_nonneg (fun w _ => pow_nonneg (w.val.nonneg x) w.mult)) hf').trans_lt hi'))
      (prod_abs_eq_one hx)

def box (z : Ambient K) : Set (Ambient K) :=
  {y | (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    (y.1-z.1) v ∈ v.adicCompletionIntegers K) ∧ ∀ w, ‖y.2 w - z.2 w‖ < 1/2}

theorem box_open (z : Ambient K) : IsOpen (box z) := by
  have h : IsOpen {a : AF K | ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      a v ∈ v.adicCompletionIntegers K} :=
    RestrictedProduct.isOpen_forall_mem
      (R := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => v.adicCompletionIntegers K) (fun _ => Valued.isOpen_valuationSubring _)
  have hh : IsOpen {y : Ambient K | ∀ w, ‖y.2 w-z.2 w‖ < 1/2} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_lt
      ((((continuous_apply w).comp continuous_snd).sub continuous_const).norm) continuous_const
  exact (h.preimage (continuous_fst.sub continuous_const)).inter hh

theorem unique_box (z : Ambient K) : {x : K | rational x ∈ box z}.Subsingleton := by
  intro x hx y hy
  apply sub_eq_zero.mp
  apply separate
  · intro v
    have h := (v.adicCompletionIntegers K).sub_mem (hx.1 v) (hy.1 v)
    rw [map_sub]
    change ((algebraMap K (AF K) x - z.1) - (algebraMap K (AF K) y - z.1)) v ∈ _ at h
    rwa [sub_sub_sub_cancel_right] at h
  · intro w
    rw [← InfinitePlace.norm_embedding_eq,map_sub]
    have a : ‖w.embedding x - z.2 w‖ < 1/2 := hx.2 w
    have b : ‖w.embedding y - z.2 w‖ < 1/2 := hy.2 w
    rw [← sub_sub_sub_cancel_right (w.embedding x) (w.embedding y) (z.2 w)]
    exact (norm_sub_le _ _).trans_lt (by linarith)

theorem finite_rational {S : Set (Ambient K)} (hc : IsCompact S) :
    {x : K | rational x ∈ S}.Finite := by
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover box box_open (by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z,by
      constructor
      · intro v; rw [sub_self]; exact (v.adicCompletionIntegers K).zero_mem
      · intro w; simp⟩)
  apply (t.finite_toSet.biUnion (fun z _ => (unique_box z).finite)).subset
  intro x hx
  obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact Set.mem_iUnion₂.mpr ⟨z,hz,h⟩

abbrev Full (K : Type) [Field K] [NumberField K] :=
  Matrix (Fin 2) (Fin 2) (AF K) × (InfinitePlace K → Tangent.Mat)

def full : G K →* Full K where
  toFun g := (g.1.val, fun w => evalArch w g.2)
  map_one' := Prod.ext rfl (funext fun _ => map_one _)
  map_mul' _ _ := Prod.ext rfl (funext fun _ => map_mul _ _ _)

theorem full_cont : Continuous (full (K := K)) :=
  (Units.continuous_val.comp continuous_fst).prodMk
    (continuous_pi fun w => (eval_cont w).comp continuous_snd)

def entry (ij : Fin 2 × Fin 2) (x : Full K) : Ambient K :=
  (x.1 ij.1 ij.2, fun w => x.2 w ij.1 ij.2)

theorem entry_cont (ij : Fin 2 × Fin 2) : Continuous (entry (K := K) ij) := by
  unfold entry
  fun_prop

theorem entry_diag (ij : Fin 2 × Fin 2) (g : RationalGroup K) :
    entry ij (full (diagonal g)) = rational (g.val ij.1 ij.2) := by
  apply Prod.ext
  · rfl
  · funext v
    exact InfinitePlace.Completion.extensionEmbedding_coe v
      ((WithAbs.equiv v.val).symm (g.val ij.1 ij.2))

theorem finite_diag {S : Set (Full K)} (h : IsCompact S) :
    {g : RationalGroup K | full (diagonal g) ∈ S}.Finite := by
  let e (g : RationalGroup K) (ij : Fin 2 × Fin 2) := g.val ij.1 ij.2
  have hi : Function.Injective e := by
    intro g k eq
    apply Units.ext
    ext i j
    exact congrFun eq (i,j)
  apply Set.Finite.of_injOn _ hi.injOn (Set.Finite.pi
    fun ij => finite_rational (h.image (entry_cont ij)))
  intro g hg ij _
  exact ⟨_,hg,entry_diag ij g⟩
end JSP1038.Adelic
