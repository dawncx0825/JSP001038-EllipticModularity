import TriangularReading

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

open Filter Topology
variable {n : ℕ}

omit [NumberField K] in
theorem same_rep (x : Gi K) : ∃ b, atInfinity b ∧ x*b = sectionAt w (tag x) (position w x) :=
  ⟨_,section_rep w x,mul_inv_cancel_left _ _⟩

omit [NumberField K] in
theorem compact_one : atInfinity (1 : Gi K) := by
  refine ⟨1,one_pos,fun v => ?_⟩
  change (evalArch v 1)ᴴ * evalArch v 1 = _ ∧ (v.IsReal → (evalArch v 1).det = _)
  simp

def back (f : Gi K → Coeff (Space w) n) (e : Tag K) (s : Space w) :=
  (f (sectionAt w e s)).compContinuousLinearMap (inverse w (sectionAt w e s))

def LocalRead (f : Gi K → Coeff (Space w) n) : Prop :=
  ∀ x, ∃ a : Family w n, ∀ᶠ y in 𝓝 x, ∀ b : Gi K, atInfinity b →
    readAt w n a (y*b) = f (y*b)

theorem back_smooth {f : Gi K → Coeff (Space w) n} (h : LocalRead w f)
    (e : Tag K) (s : Space w) : ContDiffAt ℝ ∞ (back w f e) s := by
  obtain ⟨a,ha⟩ := h (sectionAt w e s)
  apply ((a e).property.1 s (Set.mem_univ _)).congr_of_eventuallyEq
  filter_upwards [(section_cont w e).continuousAt.eventually ha] with t ht
  have q := ht 1 compact_one
  rw [mul_one] at q
  rw [back,← q,recoverSection]

theorem glue (f : Gi K → Coeff (Space w) n) (h : LocalRead w f) :
    f ∈ Set.range (readAt w n) := by
  let a : Family w n := fun e => ⟨back w f e,fun s _ => back_smooth w h e s,
    fun _ k => (k (Set.mem_univ _)).elim⟩
  refine ⟨a,?_⟩
  funext x
  obtain ⟨v,hv⟩ := h x
  obtain ⟨b,hb,e⟩ := same_rep w x
  have q := hv.self_of_nhds b hb
  rw [e] at q
  have k : (a (tag x)).val (position w x) = (v (tag x)).val (position w x) := by
    change back w f (tag x) (position w x) = _
    rw [back,← q,recoverSection]
  have r := hv.self_of_nhds 1 compact_one
  rw [mul_one] at r
  rw [← r]
  exact congrArg (fun z : Coeff (Space w) n => z.compContinuousLinearMap (forward w x)) k

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.back_smooth
#print axioms JSP1038.Flat.Triangle.glue
