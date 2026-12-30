import JSP1038.FlathAssembly
import JSP1038.AdelicForms

/-! The actual finite-adelic action on the restricted tensor product.
The local factors here are the already twisted factors. -/
noncomputable section
namespace JSP1038.FiniteTensor
open NumberField IsDedekindDomain Filter Topology Flath Congruence
open scoped TensorProduct
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K]
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev GroupAt (v : Place K) := GL (Fin 2) (v.adicCompletion K)

def atPlace (v : Place K) : Gf K →* GroupAt v :=
  Units.map (component v).mapMatrix.toMonoidHom

theorem atPlace_cont (v : Place K) : Continuous (atPlace v) := by
  apply Units.continuous_iff.mpr
  refine ⟨local_cont v,?_⟩
  simp_rw [← map_inv]
  exact (local_cont v).comp continuous_inv

def integral (v : Place K) (g : GroupAt v) : Prop :=
  ∀ i j, g.val i j ∈ v.adicCompletionIntegers K ∧ (g⁻¹).val i j ∈ v.adicCompletionIntegers K

theorem almost (g : Gf K) : ∀ᶠ v in cofinite, integral v (atPlace v g) := by
  have h (x : FiniteAdeleRing (𝓞 K) K) :
      ∀ᶠ v : Place K in cofinite, x v ∈ v.adicCompletionIntegers K := x.property
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h (g.val i j)).and (h ((g⁻¹).val i j))

theorem integral_nhds :
    ∀ᶠ g : Gf K in 𝓝 1, ∀ v, integral v (atPlace v g) := by
  let Z : Set (FiniteAdeleRing (𝓞 K) K) := {x | ∀ v, x v ∈ v.adicCompletionIntegers K}
  have hZ : IsOpen Z := RestrictedProduct.isOpen_forall_mem
    (R := fun v : Place K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun _ => Valued.isOpen_valuationSubring _)
  have m (i j : Fin 2) : (1 : Gf K).val i j ∈ Z := by
    intro v
    change (atPlace v (1 : Gf K)).val i j ∈ v.adicCompletionIntegers K
    rw [map_one,Units.val_one,Matrix.one_apply]
    split <;> simp
  have e : ∀ᶠ g : Gf K in 𝓝 1, ∀ i j, g.val i j ∈ Z :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hZ.preimage (Units.continuous_val.matrix_elem i j)).mem_nhds (m i j)
  have ei : ∀ᶠ g : Gf K in 𝓝 1, ∀ i j, (g⁻¹).val i j ∈ Z :=
    (show Tendsto (Inv.inv : Gf K → Gf K) (𝓝 1) (𝓝 1) by
      simpa using (continuous_inv.tendsto (1 : Gf K))).eventually e
  filter_upwards [e,ei] with g hg hi v i j
  exact ⟨hg i j v,hi i j v⟩

variable {Y : Place K → Type} [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)]
structure Factors (Y : Place K → Type) [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)] where
  localRep : ∀ v, Representation ℂ (GroupAt v) (Y v)
  smooth : ∀ v x, ∀ᶠ h in 𝓝 1, localRep v h x = x
  ref : ∀ v, Y v
  spherical : ∀ᶠ v in cofinite, ref v ≠ 0 ∧ ∀ h, integral v h → localRep v h (ref v) = ref v

namespace Factors
variable (F : Factors Y)

def full : Representation ℂ (Gf K) (⨂[ℂ] v, Y v) where
  toFun g := PiTensorProduct.map (fun v => F.localRep v (atPlace v g))
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    exact PiTensorProduct.map_mul _ _

theorem pure_action (g : Gf K) (y : ∀ v, Y v) :
    F.full g (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ (fun v => F.localRep v (atPlace v g) (y v)) :=
  PiTensorProduct.map_tprod _ _

theorem stable (g : Gf K) (x : ⨂[ℂ] v, Y v) (hx : x ∈ restricted F.ref) :
    F.full g x ∈ restricted F.ref := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y,hy,rfl⟩ := h
    rw [pure_action]
    apply Submodule.subset_span
    refine ⟨_,?_,rfl⟩
    filter_upwards [F.spherical,hy,almost g] with v hv he hi
    rw [he,hv.2 _ hi]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

def restrictedRep : Subrepresentation F.full where
  toSubmodule := restricted F.ref
  apply_mem_toSubmodule := F.stable

abbrev action : Representation ℂ (Gf K) (restricted F.ref) :=
  F.restrictedRep.toRepresentation

theorem smooth_pure (y : ∀ v, Y v) (hy : ∀ᶠ v in cofinite, y v = F.ref v) :
    ∀ᶠ g in 𝓝 (1 : Gf K), F.full g (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ y := by
  have hf := eventually_cofinite.mp (F.spherical.and hy)
  have all := (eventually_all_finite hf).mpr fun v _ =>
    (show Tendsto (atPlace v) (𝓝 1) (𝓝 1) by
      simpa using (atPlace_cont v).tendsto 1).eventually (F.smooth v (y v))
  filter_upwards [all,integral_nhds] with g bad hg
  rw [pure_action]
  apply congrArg
  funext v
  by_cases h : (F.ref v ≠ 0 ∧ ∀ u, integral v u → F.localRep v u (F.ref v) = F.ref v) ∧
      y v = F.ref v
  · rw [h.2,h.1.2 _ (hg v)]
  · exact bad v h

theorem smooth_full (x : ⨂[ℂ] v, Y v) (hx : x ∈ restricted F.ref) :
    ∀ᶠ g in 𝓝 (1 : Gf K), F.full g x = x := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨y,hy,rfl⟩ := h; exact F.smooth_pure y hy
  | zero => exact Eventually.of_forall fun _ => map_zero _
  | add _ _ _ _ a b => filter_upwards [a,b] with g h k; rw [map_add,h,k]
  | smul _ _ _ a => filter_upwards [a] with g h; rw [map_smul,h]

theorem smooth_global (U : Level K) (x : restricted F.ref) :
    ∃ L, x ∈ invariants F.action L := by
  let H : Subgroup (Gf K) := {
    carrier := {g | F.action g x = x}
    one_mem' := by rw [Set.mem_ofPred_eq,map_one]; rfl
    mul_mem' := by
      intro g h a b
      change F.action (g*h) x = x
      rw [map_mul,Module.End.mul_apply,b,a]
    inv_mem' := by
      intro g h
      change F.action g⁻¹ x = x
      calc
        _ = F.action g⁻¹ (F.action g x) := congrArg (F.action g⁻¹) h.symm
        _ = x := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl }
  have nh : (H : Set (Gf K)) ∈ 𝓝 1 :=
    (F.smooth_full x.val x.property).mono fun _ e => Subtype.ext e
  have ho := H.isOpen_of_mem_nhds nh
  exact ⟨⟨U.val ⊓ H,U.property.1.inter ho,U.property.2.inter_right (H.isClosed_of_isOpen ho)⟩,
    fun _ h => h.2⟩
open Adelic Adelic.Sections
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] (restricted F.ref : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem of_local_forms (U : Level K) (A : ArchComplex K)
    (o : Origin A ((Tangent.arch K).action F.action) (bottomDegree K))
    (P : ∀ L h, LocalForm L (baseGood U L h) o) :
    Embeds (Copies F.action) (targetAction K (bottomDegree K)) ∧
      Embeds F.action (totalAction K) :=
  Adelic.of_local_forms U F.action (F.smooth_global U) o P

end Factors
end JSP1038.FiniteTensor
