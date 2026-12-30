import TriangularCompact
import OrbitHeight
import OrbitCutoff
import TriangularSlices

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

open Adelic.Sections Adelic.Sections.ArchComplex Filter Topology
variable {U : Level K}

theorem fiber_compat (g : RationalGroup K) {x y : X U} (e : finitePart U x = finitePart U y) :
    finitePart U (g • x) = finitePart U (g • y) := by
  induction x using Quot.inductionOn with
  | h x =>
    induction y using Quot.inductionOn with
    | h y =>
      have k : x.1⁻¹ * y.1 ∈ U.val := QuotientGroup.eq.mp e
      apply QuotientGroup.eq.mpr
      change ((JSP1038.diagonal g).1 * x.1)⁻¹ * ((JSP1038.diagonal g).1 * y.1) ∈ U.val
      simpa only [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left] using k

theorem fiber_stable (x : X U) : ∀ᶠ y in 𝓝 x, finitePart U y = finitePart U x := by
  let : DiscreteTopology (Gf K ⧸ U.val) := QuotientGroup.discreteTopology U.property.1
  have h : {finitePart U x} ∈ 𝓝 (finitePart U x) :=
    (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
  exact (finite_cont U).continuousAt h

def orbitData (B : Good U) : Window.Data (RationalGroup K) (X U) :=
  letI := B.lc
  letI := B.proper
  Window.ofHeight (finitePart U) (radial w U) (radial_cont w U)
    (radial_compact w U) fiber_stable fiber_compat

theorem radial_smooth (y : Gf K) (e : Tag K) (g : RationalGroup K) :
    ContDiff ℝ ∞ (fun s => radial w U (g • Adelic.mk U (y,sectionAt w e s))) := by
  have h := toEuclidean.contDiff.comp (position_smooth w (JSP1038.diagonal g).2 e)
  exact h.norm_sq ℝ

theorem regular_cut (B : Good U) : RegularCut w (orbitData w B).cutoff := by
  intro y e
  let F (s : Space w) := Adelic.mk U (y,sectionAt w e s)
  have h : Continuous F := continuous_quot_mk.comp
    (continuous_const.prodMk (section_cont w e))
  exact Complex.ofRealCLM.contDiff.comp
    ((orbitData w B).weight_smooth F h (radial_smooth w (U := U) y e))

def averages (B : Good U) (n : ℕ) : (archComplex w).Average U n :=
  (chart w _ (regular_cut w B) n).average

def charts (B : Good U) (T : (archComplex w).Truncation U) : (archComplex w).Charts U :=
  ⟨T,averages w B⟩

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.regular_cut
#print axioms JSP1038.Flat.Triangle.averages
#print axioms JSP1038.Flat.Triangle.charts
