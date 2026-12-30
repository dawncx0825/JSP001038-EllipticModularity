import ProductMap

/-! A single archimedean coefficient detecting the bottom space suffices.
The representation and all finite translations are those from the product. -/
noncomputable section
namespace JSP1038.Realization.Model
open MainClauses.ArithmeticGeometry.FlathDecomposition
open NumberField Matrix AutomorphicRepresentation LocalCorrespondence
open Adelic Adelic.Sections FiniteTensor
open scoped TensorProduct
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K]
variable {r : Rec} {π : Rep K 2} {ψ : Fam K 2} (M : Model r π ψ)

abbrev GA (K : Type) [Field K] [NumberField K] := RamanujanSelberg.G K 2

def proj : GA K →* Gf K :=
  GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRingOf K))

theorem section_proj (g : Gf K) : proj (finiteAdelicInclusion g) = g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ((1 : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad K)) i j).2 +
    (g.val - 1) i j = g.val i j
  have he : ((1 : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad K)) i j).2 =
      (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRingOf K)) i j := by
    simp only [Matrix.one_apply]
    split <;> rfl
  rw [he,Matrix.sub_apply,add_sub_cancel]

theorem detect (u : M.arch ⊗[ℂ] (M.fin : Type))
    (h : ∀ g : Gf K, ∀ z : GA K, proj z = 1 →
      M.realize (TensorProduct.map LinearMap.id (M.factors.twisted.action g) u) z = 0) :
    u = 0 := by
  apply M.injective
  rw [map_zero]
  funext x
  let g := proj x
  let z := x * (finiteAdelicInclusion g)⁻¹
  have hz : proj z = 1 := by unfold z; rw [map_mul,map_inv,section_proj]; exact mul_inv_cancel _
  have hv := h g z hz
  rw [M.twisted] at hv
  change (∏ᶠ v, half v (atPlace v g)) * M.realize u (z * finiteAdelicInclusion g) = 0 at hv
  have hn : (∏ᶠ v, half v (atPlace v g)) ≠ 0 := by
    let f := fun v => half v (atPlace v g)
    have hf : (Function.mulSupport f).Finite :=
      (almost g).mono fun v hv => half_integral v _ hv
    rw [finprod_eq_prod _ hf]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by
      intro h0
      change half v (atPlace v g) = 0 at h0
      have a := map_mul (half v) (atPlace v g) ((atPlace v g)⁻¹)
      rw [mul_inv_cancel,map_one,h0,zero_mul] at a
      exact one_ne_zero a
  have eq : z * finiteAdelicInclusion g = x := inv_mul_cancel_right _ _
  rw [eq] at hv
  exact (mul_eq_zero.mp hv).resolve_left hn

abbrev W (K : Type) [Field K] [NumberField K] := (Tangent.arch K).W
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable {A : ArchComplex K}
abbrev bottomAction : Representation ℂ (Gf K) (W K ⊗[ℂ] (M.fin : Type)) := (Tangent.arch K).action M.factors.twisted.action

structure Coefficient (o : Origin A M.bottomAction (bottomDegree K)) where
  probe : W K →ₗ[ℂ] M.arch
  inj : Function.Injective probe
  read : ∀ z : GA K, proj z = 1 → (A.X (bottomDegree K) : Type) →ₗ[ℂ] ℂ
  value : ∀ (v : W K ⊗[ℂ] (M.fin : Type)) z hz, read z hz (o.ev v) =
    M.realize (TensorProduct.map probe LinearMap.id v) z

variable {o : Origin A M.bottomAction (bottomDegree K)}

theorem interchange {B C D : Type}
    [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D]
    [Module ℂ B] [Module ℂ C] [Module ℂ D] (p : B →ₗ[ℂ] C) (q : D →ₗ[ℂ] D)
    (x : B ⊗[ℂ] D) :
    TensorProduct.map LinearMap.id q (TensorProduct.map p LinearMap.id x) =
    TensorProduct.map p LinearMap.id (TensorProduct.map LinearMap.id q x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul y z => simp only [TensorProduct.map_tmul,LinearMap.id_apply]

theorem probe_zero {B C D : Type}
    [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D]
    [Module ℂ B] [Module ℂ C] [Module ℂ D] (p : B →ₗ[ℂ] C)
    (hp : Function.Injective p) (v : B ⊗[ℂ] D)
    (he : TensorProduct.map p LinearMap.id v = 0) : v = 0 := by
  let : AddCommGroup B := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective p (LinearMap.ker_eq_bot.mpr hp)
  have e : (TensorProduct.map q (LinearMap.id : D →ₗ[ℂ] D)).comp
      (TensorProduct.map p LinearMap.id) = LinearMap.id := by
    apply TensorProduct.ext'
    intro y x
    rw [LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
      ← LinearMap.comp_apply q p,hq]
    rfl
  have a := LinearMap.congr_fun e v
  rw [LinearMap.comp_apply,he,map_zero,LinearMap.id_apply] at a
  exact a.symm

theorem faithful_coefficient (d : M.Coefficient o) (v : W K ⊗[ℂ] (M.fin : Type))
    (h : ∀ g, o.ev (M.bottomAction g v) = 0) : v = 0 := by
  have he : TensorProduct.map d.probe LinearMap.id v = 0 := by
    apply M.detect
    intro g z hz
    have ht := (d.value (M.bottomAction g v) z hz).symm.trans (by rw [h,map_zero])
    have comm : TensorProduct.map (LinearMap.id : M.arch →ₗ[ℂ] M.arch)
        (M.factors.twisted.action g) (TensorProduct.map d.probe LinearMap.id v) =
        TensorProduct.map d.probe LinearMap.id (M.bottomAction g v) := by
      let q : Module.End ℂ (M.fin : Type) := M.factors.twisted.action g
      exact interchange d.probe q v
    exact (congrArg (fun t => M.realize t z) comm).trans ht
  exact probe_zero d.probe d.inj v he

theorem embeds (d : M.Coefficient o)
    (P : ∀ L, (actualTower (maximal K)).good L → Bounds L o) :
    Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds M.factors.twisted.action (totalAction K) :=
  of_bounds M.factors o (M.faithful_coefficient d) P

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.detect
#print axioms JSP1038.Realization.Model.embeds
