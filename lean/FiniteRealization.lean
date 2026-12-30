import JSP1038.HalfTwist
import JSP1038.CuspBounds
import LocalParameter
import Results.AllFields.RestrictedTensorProducts.Statement

/-! The same finite factors in the Flath product, the local correspondence
and the restricted tensor action used by the cohomology construction. -/
noncomputable section
namespace JSP1038.Realization
open NumberField Matrix Filter Topology PiTensorProduct
open MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation LocalCorrespondence
open scoped Classical TensorProduct
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [NumberField K]

theorem integral_iff (v : Pl K) (g : FiniteTensor.GroupAt v) :
    FiniteTensor.integral v g ↔ g ∈ KO v 2 := by
  constructor
  · intro h
    let f := (v.adicCompletionIntegers K).subtype
    let A : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K) :=
      fun i j => ⟨g.val i j,(h i j).1⟩
    let B : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K) :=
      fun i j => ⟨(g⁻¹).val i j,(h i j).2⟩
    have inj : Function.Injective (fun x : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K) => f.mapMatrix x) := by
      intro a b e
      apply Matrix.ext
      intro i j
      exact Subtype.ext (congrFun (congrFun e i) j)
    have ha : f.mapMatrix A = g.val := rfl
    have hb : f.mapMatrix B = (g⁻¹).val := rfl
    have hab : A * B = 1 := inj (by dsimp only; rw [map_mul,ha,hb,Units.mul_inv,map_one])
    have hba : B * A = 1 := inj (by dsimp only; rw [map_mul,hb,ha,Units.inv_mul,map_one])
    exact ⟨⟨A,B,hab,hba⟩,Units.ext rfl⟩
  · rintro ⟨u,rfl⟩ i j
    exact ⟨(u.val i j).property,((u⁻¹).val i j).property⟩

variable {r : Rec} {π : Rep K 2} {ψ : Fam K 2}

structure Model (r : Rec) (π : Rep K 2) (ψ : Fam K 2) where
  c : Components K 2
  recData : c.Rec r ψ
  loc : c.HasLocalComponents π
  cusp : π.Cuspidal
  e : ∀ p, c.V p
  hs : c.Spherical e
  T : (⨂[ℂ] p, c.V p) →ₗ[ℂ] AdelicFunction K 2
  prod : c.IsProduct π e T

theorem model (D : Result) {a : ArtinMapFamily} {ε : EpsilonFactorFunction}
    (h : IsLocalLanglandsData a ε r) (hc : π.Cuspidal) (hr : π.Rec r ψ) :
    Nonempty (Model r π ψ) := by
  have F := (D.2 K).1 2 π
  obtain ⟨c,hl⟩ := F.2.1
  obtain ⟨⟨e,hs⟩,hp,_⟩ := (F.2.2 c).2 hl
  obtain ⟨T,hT⟩ := hp e hs
  have hrec := (((D.2 K).2 a ε r h 2 π).2 ψ hr).2.1 c
  exact ⟨⟨c,hrec.mp hl,hl,hc,e,hs,T,hT⟩⟩

namespace Model
variable (M : Model r π ψ)

def factors : FiniteTensor.Factors (fun v => (M.c.fin v).V) where
  localRep v := (M.c.fin v).π
  smooth v x := ((M.c.fin v).smooth x).mem_nhds (show (M.c.fin v).π 1 x = x by rw [map_one]; rfl)
  ref v := M.e (.inl v)
  spherical := by
    filter_upwards [M.hs] with v hv
    exact ⟨hv.1,fun g hg => (hv.2 _).mpr ⟨1,(one_smul ℂ _).symm⟩ g ((integral_iff v g).mp hg)⟩

theorem local_eq (v : Pl K) (g : FiniteTensor.GroupAt v) :
    M.factors.twisted.localRep v g = (LocalParameter.halfTwist (M.c.fin v)).π g := rfl

theorem parameter {a : ArtinMapFamily} {ε : EpsilonFactorFunction}
    (h : IsLocalLanglandsData a ε r) (v : Pl K)
    (R : (lf v).W → LocalCorrespondence.Mat 2) (N : LocalCorrespondence.Mat 2)
    (hR : ∃ X : GL (Fin 2) ℂ, (ψ.fin v).N * X.val = X.val * N ∧
      ∀ w, (ψ.fin v).ρ w * X.val = X.val * R w) :
    ∃ B : GL (Fin 2) ℂ, (r _ 2 (LocalParameter.halfTwist (M.c.fin v))).N * B.val = B.val * N ∧
      ∀ w, (r _ 2 (LocalParameter.halfTwist (M.c.fin v))).ρ w * B.val =
        B.val * (LF.nrm (1/2) w • R w) :=
  LocalParameter.compatibility _ h _ (M.recData.1 v) R N hR

theorem faithful (t : ⨂[ℂ] p, M.c.V p) (ht : t ∈ restricted M.e) (hz : M.T t = 0) :
    t = 0 := M.prod.injective t ht (hz.symm ▸ π.W.zero_mem)

theorem onto : (restricted M.e).map M.T = π.V := by
  simpa only [M.cusp.2.1,sup_bot_eq] using M.prod.onto

theorem finite (g : Gf K) (y y' : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p)
    (hf : ∀ v, y' (.inl v) = M.factors.localRep v (FiniteTensor.atPlace v g) (y (.inl v)))
    (hi : ∀ w, y' (.inr w) = y (.inr w)) :
    M.T (tprod ℂ y') = rt (finiteAdelicInclusion g) (M.T (tprod ℂ y)) := by
  have h := M.prod.finite g (fun v => FiniteTensor.atPlace v g) y y' hy (fun _ _ _ => rfl) hf hi
  rwa [M.cusp.2.1,Submodule.mem_bot,sub_eq_zero] at h

end Model
end JSP1038.Realization
#print axioms JSP1038.Realization.model
#print axioms JSP1038.Realization.Model.parameter
#print axioms JSP1038.Realization.Model.finite
