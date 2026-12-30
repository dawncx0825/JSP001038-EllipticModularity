import CuspChange
import FlowFactor

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


open Direct

def scalarAt (z : Gi K) := ∃ r : ℝ, 0 < r ∧ ∀ v, evalArch v z = (r : ℂ) • (1 : Mat)

omit [NumberField K] in
theorem scalarAt.comm {z : Gi K} (a : scalarAt z) (x : Gi K) : z*x = x*z := by
  obtain ⟨r,_,e⟩ := a
  funext v
  have q : evalArch v (z*x) = evalArch v (x*z) := by
    rw [map_mul,map_mul,e,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (InfinitePlace.Completion.isometry_extensionEmbedding v).injective
    (congrArg (fun m => m i j) q)

omit [NumberField K] in
theorem scalarAt.inf {z : Gi K} (a : scalarAt z) : atInfinity z := by
  obtain ⟨r,p,e⟩ := a
  refine ⟨r,p,fun v => ?_⟩
  change (evalArch v z)ᴴ * evalArch v z = _ ∧ (v.IsReal → (evalArch v z).det = _)
  rw [e,conjTranspose_smul,show star (r : ℂ) = _ from Complex.conj_ofReal r,
    conjTranspose_one,Matrix.smul_mul,one_mul,smul_smul,← sq,det_smul,Fintype.card_fin,
    det_one,mul_one]
  exact ⟨rfl,fun _ => rfl⟩

omit [NumberField K] in
theorem scalarAt.action {z : Gi K} (a : scalarAt z) : Triangle.act w z = id := by
  funext s
  rw [Triangle.act,a.comm,(same_pos w _ z a.inf).2,pos_section]
  rfl

omit [NumberField K] in
theorem remove_scalar {g : Gi K} (h : atInfinity g) :
    ∃ b z : Gi K, scales 1 b ∧ atInfinity b ∧ scalarAt z ∧ g = b*z := by
  obtain ⟨r,p,h⟩ := h
  let A := fun _ : Unit => (r : ℂ) • (1 : Mat)
  have t (v : InfinitePlace K) : ∀ u i j, v.IsReal → conj (A u i j) = A u i j := by
    intro u i j _
    by_cases e : i = j <;> simp [A,e]
  have q : ∀ u, (A u).det ≠ 0 := by simp [A,p.ne']
  let z : Gi K := fun v => liftGL v A (t v) q ()
  have e (v : InfinitePlace K) : evalArch v z = (r : ℂ) • (1 : Mat) :=
    lift_eq v A (t v) ()
  have m (v : InfinitePlace K) := factor_at g z v r p (h v) (e v)
  have k : scales 1 (g*z⁻¹) := by
    intro v
    simpa only [Complex.ofReal_one,one_pow,one_smul] using (m v).1
  refine ⟨_,z,k,⟨1,one_pos,fun v => ⟨k v,fun b => ?_⟩⟩,⟨r,p,e⟩,(inv_mul_cancel_right g z).symm⟩
  simpa only [Complex.ofReal_one,one_pow] using! (m v).2 b

end JSP1038.Siegel
#print axioms JSP1038.Siegel.scalarAt.comm
#print axioms JSP1038.Siegel.scalarAt.inf
#print axioms JSP1038.Siegel.scalarAt.action
#print axioms JSP1038.Siegel.remove_scalar
