import Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.RepresentationTheory.Irreducible
import JSP1038.Local

/-! Half norm twist in the original gln local representation type. -/
noncomputable section
namespace JSP1038.LocalParameter
open LocalCorrespondence Matrix Topology Filter
set_option maxHeartbeats 2400000
variable {x : LF}

def chi (x : LF) : x.Kˣ →* ℂˣ where
  toFun a := Units.mk0 (Real.sqrt ‖a.val‖ : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr a.ne_zero)).ne')
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Real.sqrt_mul (norm_nonneg _),
      Complex.ofReal_mul])

theorem chi_cont (x : LF) : Continuous (chi x) := by
  have c : Continuous (fun a : x.Kˣ => (chi x a).val) :=
    Complex.continuous_ofReal.comp (Units.continuous_val.norm.sqrt)
  refine Units.continuous_iff.mpr ⟨c,?_⟩
  simp_rw [← map_inv]
  exact c.comp continuous_inv

theorem chi_art {a : ArtinMapFamily} (h : IsArt a) (w : x.W) :
    (chi x (a x w)).val = LF.nrm (1/2) w := by
  change (Real.sqrt ‖(a x w).val‖ : ℂ) = _
  rw [(h x).2.1 w,Real.sqrt_eq_rpow,← Real.rpow_intCast_mul (Nat.cast_nonneg _),
    Complex.ofReal_cpow (Nat.cast_nonneg _),LF.nrm]
  push_cast
  rfl

theorem near_one : ∀ᶠ u : x.Kˣ in 𝓝 1, chi x u = 1 := by
  have ho : IsOpen (x.v.adicCompletionIntegers x.F : Set x.K) := Valued.isOpen_valuationSubring _
  have e : ∀ᶠ u : x.Kˣ in 𝓝 1, ‖u.val‖ ≤ 1 := by
    filter_upwards [(ho.preimage Units.continuous_val).mem_nhds
      (show (1 : x.Kˣ).val ∈ x.v.adicCompletionIntegers x.F from
        (x.v.adicCompletionIntegers x.F).one_mem)] with u h
    exact Valued.toNormedField.norm_le_one_iff.mpr h
  have ei := (show Tendsto (Inv.inv : x.Kˣ → x.Kˣ) (𝓝 1) (𝓝 1) by
    simpa using continuous_inv.tendsto (1 : x.Kˣ)).eventually e
  filter_upwards [e,ei] with u hu hi
  have k : ‖u.val‖ * ‖(u⁻¹).val‖ = 1 := by rw [← norm_mul,Units.mul_inv,norm_one]
  have d := le_antisymm hu (k ▸ mul_le_of_le_one_right (norm_nonneg _) hi)
  apply Units.ext
  change (Real.sqrt ‖u.val‖ : ℂ) = 1
  rw [d,Real.sqrt_one,Complex.ofReal_one]

variable (σ : Irr x 2)
def twisted : Representation ℂ (x.G 2) σ.V where
  toFun g := (chi x (GeneralLinearGroup.det g)).val • σ.π g
  map_one' := by simp
  map_mul' g h := by
    ext y
    simp only [map_mul, Units.val_mul, Module.End.mul_apply,LinearMap.smul_apply,map_smul,mul_smul]
    exact smul_comm _ _ _

theorem smooth (v : σ.V) : IsOpen {g | twisted σ g v = v} := by
  have h : ∀ᶠ g : x.G 2 in 𝓝 1, twisted σ g v = v := by
    have d : Tendsto (GeneralLinearGroup.det : x.G 2 → x.Kˣ) (𝓝 1) (𝓝 1) := by
      simpa using (GeneralLinearGroup.continuous_det.tendsto (1 : x.G 2))
    filter_upwards [d.eventually near_one,(σ.smooth v).mem_nhds
      (show σ.π 1 v = v by rw [map_one]; rfl)] with g e f
    change (chi x (GeneralLinearGroup.det g)).val • σ.π g v = v
    rw [e,Units.val_one,one_smul]
    exact f
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have l : Tendsto (fun k : x.G 2 => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    have c : Continuous (fun k => g⁻¹ * k) := continuous_const.mul continuous_id
    rw [← inv_mul_cancel g]
    exact c.tendsto g
  filter_upwards [l.eventually h] with k hk
  have a := congrArg (twisted σ g) hk
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at a
  exact a.trans hg

def subOrder : Subrepresentation σ.π ≃o Subrepresentation (twisted σ) where
  toFun S := ⟨S.toSubmodule,fun g _ h =>
    S.toSubmodule.smul_mem (chi x (GeneralLinearGroup.det g)).val (S.apply_mem_toSubmodule g h)⟩
  invFun S := ⟨S.toSubmodule,fun g v h => by
    have hv := S.apply_mem_toSubmodule g h
    let c := chi x (GeneralLinearGroup.det g)
    change c.val • σ.π g v ∈ S.toSubmodule at hv
    have hs := S.toSubmodule.smul_mem (c⁻¹).val hv
    rw [smul_smul,Units.inv_mul,one_smul] at hs
    exact hs⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def halfTwist : Irr x 2 where
  V := σ.V
  π := twisted σ
  smooth := smooth σ
  irr := (subOrder σ).isSimpleOrder_iff.mp σ.irr

theorem character : σ.IsDetCharacterTwist (chi x) (halfTwist σ) :=
  ⟨LinearEquiv.refl ℂ σ.V,fun _ _ => rfl⟩

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

theorem compatibility (h : IsLocalLanglandsData a ε r)
    (U : WD x 2) (hu : (r x 2 σ).Iso U)
    (R : x.W → LocalCorrespondence.Mat 2) (N : LocalCorrespondence.Mat 2)
    (hR : ∃ X : GL (Fin 2) ℂ, U.N * X.val = X.val * N ∧
      ∀ w, U.ρ w * X.val = X.val * R w) :
    ∃ B : GL (Fin 2) ℂ, (r x 2 (halfTwist σ)).N * B.val = B.val * N ∧
      ∀ w, (r x 2 (halfTwist σ)).ρ w * B.val = B.val * (LF.nrm (1/2) w • R w) := by
  obtain ⟨X,hx,hx'⟩ := hR
  obtain ⟨Y,hy,hy'⟩ := hu
  obtain ⟨Z,hz,hz'⟩ := h.2.2.tw x 2 σ (halfTwist σ) (chi x) (chi_cont x) (character σ)
  apply JSP1038.twist_transport R U.ρ (r x 2 σ).ρ (r x 2 (halfTwist σ)).ρ
    N U.N (r x 2 σ).N (r x 2 (halfTwist σ)).N (LF.nrm (1/2))
    X Y Z hx hx' hy hy' hz
  intro w
  exact (hz' w).trans (by rw [chi_art h.1])

theorem at_all_places {K : Type} [Field K] [NumberField K]
    (h : IsLocalLanglandsData a ε r)
    (π : AutomorphicRepresentation.Rep K 2) (ψ : AutomorphicRepresentation.Fam K 2)
    (hr : π.Rec r ψ) :
    ∃ S : ∀ v : RamanujanSelberg.Pl K, Irr (lf v) 2,
      ∀ v, π.Loc v (S v).π ∧ (r _ 2 (S v)).Iso (ψ.fin v) ∧
        ∀ (R : (lf v).W → LocalCorrespondence.Mat 2) (N : LocalCorrespondence.Mat 2),
        (∃ X : GL (Fin 2) ℂ, (ψ.fin v).N * X.val = X.val * N ∧
          ∀ w, (ψ.fin v).ρ w * X.val = X.val * R w) →
        ∃ B : GL (Fin 2) ℂ,
          (r _ 2 (halfTwist (S v))).N * B.val = B.val * N ∧
          ∀ w, (r _ 2 (halfTwist (S v))).ρ w * B.val = B.val * (LF.nrm (1/2) w • R w) := by
  choose S hS using hr.1
  exact ⟨S,fun v => ⟨(hS v).1,(hS v).2,compatibility (S v) h _ (hS v).2⟩⟩

end JSP1038.LocalParameter
