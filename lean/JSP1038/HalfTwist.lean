import JSP1038.CompactLevel
import JSP1038.Local

/-! Positive half determinant twist for the finite factors. -/
noncomputable section
namespace JSP1038.FiniteTensor
open NumberField IsDedekindDomain Filter Topology
open scoped TensorProduct
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K] (v : Place K)

def half : GroupAt v →* ℂ where
  toFun g := Real.sqrt ‖g.val.det‖
  map_one' := by simp
  map_mul' g h := by
    rw [Units.val_mul,Matrix.det_mul,norm_mul,Real.sqrt_mul (norm_nonneg _),Complex.ofReal_mul]

theorem half_integral (g : GroupAt v) (h : integral v g) : half v g = 1 := by
  have aux (x : GroupAt v) (hx : ∀ i j, x.val i j ∈ v.adicCompletionIntegers K) :
      ‖x.val.det‖ ≤ 1 := by
    apply Valued.toNormedField.norm_le_one_iff.mpr
    rw [Matrix.det_fin_two]
    exact (v.adicCompletionIntegers K).sub_mem
      (mul_mem (hx _ _) (hx _ _)) (mul_mem (hx _ _) (hx _ _))
  have e : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
    rw [← norm_mul,← Matrix.det_mul,Units.mul_inv,Matrix.det_one,norm_one]
  have d : ‖g.val.det‖ = 1 := le_antisymm (aux g fun i j => (h i j).1)
    (e ▸ mul_le_of_le_one_right (norm_nonneg _) (aux g⁻¹ fun i j => (h i j).2))
  change (Real.sqrt ‖g.val.det‖ : ℂ) = 1
  rw [d,Real.sqrt_one,Complex.ofReal_one]

theorem integral_near : ∀ᶠ g : GroupAt v in 𝓝 1, integral v g := by
  have ho : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring _
  have e : ∀ᶠ g : GroupAt v in 𝓝 1, ∀ i j, g.val i j ∈ v.adicCompletionIntegers K := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (ho.preimage (Units.continuous_val.matrix_elem i j)).mem_nhds ?_
    change (1 : GroupAt v).val i j ∈ v.adicCompletionIntegers K
    rw [Units.val_one,Matrix.one_apply]
    split <;> simp
  have ei := (show Tendsto (Inv.inv : GroupAt v → GroupAt v) (𝓝 1) (𝓝 1) by
    simpa using continuous_inv.tendsto (1 : GroupAt v)).eventually e
  filter_upwards [e,ei] with g a b i j
  exact ⟨a i j,b i j⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def twist (π : Representation ℂ (GroupAt v) V) : Representation ℂ (GroupAt v) V where
  toFun g := half v g • π g
  map_one' := by simp
  map_mul' g h := by
    ext x
    simp only [map_mul,Module.End.mul_apply,LinearMap.smul_apply,map_smul,mul_smul]
    exact smul_comm _ _ _

variable {Y : Place K → Type} [∀ w, AddCommGroup (Y w)] [∀ w, Module ℂ (Y w)]
namespace Factors
variable (F : Factors Y)
def twisted : Factors Y where
  localRep w := twist w (F.localRep w)
  smooth w x := by
    filter_upwards [integral_near w,F.smooth w x] with g a b
    change half w g • F.localRep w g x = x
    rw [half_integral w g a,b,one_smul]
  ref := F.ref
  spherical := by
    filter_upwards [F.spherical] with w hw
    refine ⟨hw.1,fun g h => ?_⟩
    change half w g • F.localRep w g (F.ref w) = F.ref w
    rw [half_integral w g h,hw.2 g h,one_smul]

theorem twist_action (g : Gf K) (x : Flath.restricted F.ref) :
    F.twisted.action g x = (∏ᶠ w, half w (atPlace w g)) • F.action g x := by
  classical
  let c := fun w => half w (atPlace w g)
  have hc : (Function.mulSupport c).Finite :=
    (almost g).mono fun w h => half_integral w _ h
  apply Subtype.ext
  change F.twisted.full g x.val = (∏ᶠ w, c w) • F.full g x.val
  rw [finprod_eq_prod _ hc]
  generalize x.val = z
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    rw [map_smul,map_smul,pure_action,pure_action,smul_comm (∏ w ∈ hc.toFinset, c w)]
    congr 1
    rw [← MultilinearMap.map_piecewise_smul]
    apply congrArg
    funext w
    change c w • F.localRep w (atPlace w g) (y w) = _
    by_cases h : w ∈ hc.toFinset
    · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    · have e : c w = 1 := by simpa [Function.mem_mulSupport] using h
      rw [Finset.piecewise_eq_of_notMem _ _ _ h,e,one_smul]
  | add a b ha hb => rw [map_add,map_add,ha,hb,smul_add]

theorem smooth_twist (x : Flath.restricted F.ref) :
    ∃ L, x ∈ invariants F.twisted.action L :=
  F.twisted.smooth_global (maximal K) x

open Adelic Adelic.Sections
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] (Flath.restricted F.ref : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem of_twisted_forms {A : ArchComplex K}
    (o : Origin A ((Tangent.arch K).action F.twisted.action) (bottomDegree K))
    (P : ∀ L h, LocalForm L (baseGood (maximal K) L h) o) :
    Embeds (Copies F.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds F.twisted.action (totalAction K) :=
  F.twisted.of_local_forms (maximal K) A o P
end Factors
end JSP1038.FiniteTensor
