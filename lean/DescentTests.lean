import DescentScalar
import DescentLocality

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

theorem overlap_tests (r : RegularCut w W) (B : Good U) (b : BoundedOverlap W) :
    FiniteTests (windows w r B) := by
  obtain ⟨A,L,h⟩ := b
  intro p
  let := tags_finite (K := K)
  let J := Tuples (↥L) (p+1) × ↥A × Tag K
  let q : Column (WindowResolution w r B) 0 (p+1) →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j =>
    (readScalar w U j.2.1.val (sectionAt w j.2.2 0)).comp
      (LinearMap.proj (fun i => (j.1 i).val))
  refine ⟨J,inferInstance,q,?_⟩
  intro F e d z t x hx
  let a := t 0
  let y := JSP1038.diagonal a⁻¹ * x
  let u := fun i => a⁻¹ * t i
  obtain ⟨hy,hu⟩ := recenter t x hx
  obtain ⟨⟨c,hc,cy⟩,k⟩ := h y hy
  let l : Tuples (↥L) (p+1) := fun i => ⟨u i,k _ (hu i)⟩
  have m : readScalar w U c (sectionAt w (tag y.2) 0) (F u) = 0 :=
    congrFun z (l,⟨c,hc⟩,tag y.2)
  have v := detect_scalar w r (F u) (d u) c y cy m
  have E : F t = ((WindowResolution w r B).X 0).ρ a (F u) := by
    rw [← e]
    exact congrArg F (funext fun i => (mul_inv_cancel_left a (t i)).symm)
  rw [E]
  exact ((chart w W r 0).left a (F u) x).trans v

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.overlap_tests
