import GaussianModel.Ramanujan.Automorphic.Volume.Reduction
import JSP1038.Proper

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

open RamanujanBound.Cusp GaussianFoundations.Ideles

def infiniteProj (v : InfinitePlace K) : Adele K →+* v.Completion :=
  (Pi.evalRingHom (fun v : InfinitePlace K => v.Completion) v).comp
    (RingHom.fst (InfiniteAdeleRing K) (AF K))

def finiteProj : Adele K →+* AF K :=
  RingHom.snd (InfiniteAdeleRing K) (AF K)

def divide : GA 2 K →* G K :=
  (GeneralLinearGroup.map finiteProj).prod
    (MonoidHom.pi fun v => GeneralLinearGroup.map (infiniteProj v))

theorem divide_cont : Continuous (divide (K := K)) := by
  have a : Continuous (finiteProj (K := K)) := continuous_snd
  have b (v : InfinitePlace K) : Continuous (infiniteProj v) :=
    (continuous_apply v).comp continuous_fst
  exact a.generalLinearGroup_map.prodMk (continuous_pi fun v => (b v).generalLinearGroup_map)

theorem divide_global (g : RationalGroup K) : divide (global g) = JSP1038.diagonal g := by
  exact Prod.ext (GeneralLinearGroup.ext fun _ _ => rfl)
    (funext fun _ => GeneralLinearGroup.ext fun _ _ => rfl)

def joinMat (g : G K) : Matrix (Fin 2) (Fin 2) (Adele K) :=
  Matrix.of fun i j => (fun v => (g.2 v).val i j,g.1.val i j)

theorem complete (g : G K) : joinMat g * joinMat g⁻¹ = 1 := by
  let p := joinMat g * joinMat g⁻¹
  have f : p.map finiteProj = 1 := by
    unfold p
    rw [Matrix.map_mul]
    exact g.1.val_inv
  have a (v : InfinitePlace K) : p.map (infiniteProj v) = 1 := by
    unfold p
    rw [Matrix.map_mul]
    exact (g.2 v).val_inv
  apply Matrix.ext
  intro i j
  apply Prod.ext
  · funext v
    have h : p.map (infiniteProj v) = (1 : Matrix (Fin 2) (Fin 2) (Adele K)).map
        (infiniteProj v) := by rw [a]; simp
    exact congrArg (fun m => m i j) h
  · have h : p.map finiteProj = (1 : Matrix (Fin 2) (Fin 2) (Adele K)).map finiteProj :=
      by rw [f]; simp
    exact congrArg (fun m => m i j) h

theorem divide_onto : Function.Surjective (divide (K := K)) := by
  intro x
  exact ⟨⟨joinMat x,joinMat x⁻¹,complete x,mul_eq_one_comm.mp (complete x)⟩,
    Prod.ext (GeneralLinearGroup.ext fun _ _ => rfl)
      (funext fun _ => GeneralLinearGroup.ext fun _ _ => rfl)⟩

theorem reduced : ∃ P : Set (G K), IsCompact P ∧ ∀ x : G K,
    ∃ (g : RationalGroup K) (t : Fin 2 → ℝ) (z : G K), Antitone t ∧ z ∈ P ∧
      JSP1038.diagonal g * x = divide (torus K t) * z := by
  obtain ⟨D,k,h⟩ := reduction 2 K
  refine ⟨divide '' D,k.image divide_cont,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := divide_onto x
  obtain ⟨g,t,e,z,m,rfl⟩ := h y
  refine ⟨g⁻¹,t,divide z,e,⟨_,m,rfl⟩,?_⟩
  rw [← divide_global,← map_mul,map_inv,← mul_assoc,inv_mul_cancel_left,map_mul]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.divide_cont
#print axioms JSP1038.Siegel.divide_onto
#print axioms JSP1038.Siegel.reduced
