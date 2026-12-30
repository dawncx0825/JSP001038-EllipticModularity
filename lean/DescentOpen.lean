import TriangularCutoff
import DescentWindows

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

def active (W : Cutoff U) (t : Tuples (RationalGroup K) p) (x : G K) :=
  ∀ i, W.w ((t i)⁻¹ • Adelic.mk U x) ≠ 0

theorem active_cons {t : Tuples (RationalGroup K) p} {x : G K} (h : active W t x)
    {g : RationalGroup K} (m : W.w (g⁻¹ • Adelic.mk U x) ≠ 0) :
    active W (Fin.cons g t) x := by
  intro i
  cases i using Fin.cases
  · simpa only [Fin.cons_zero] using m
  · simpa only [Fin.cons_succ] using h _

theorem active_rep (t : Tuples (RationalGroup K) p) (y : Gf K) (x : Gi K)
    (h : active W t (y,x)) :
    active W t (y,sectionAt w (tag x) (position w x)) := by
  have e : Adelic.mk U (y,x) = Adelic.mk U (y,sectionAt w (tag x) (position w x)) := by
    apply (mk_eq_iff U _ _).mpr
    exact ⟨by change y⁻¹ * y ∈ U.val; simp,section_rep w x⟩
  intro i
  rw [← e]
  exact h i

theorem active_open (r : RegularCut w W) (t : Tuples (RationalGroup K) p)
    (y : Gf K) (e : Tag K) (s : Space w) (h : active W t (y,sectionAt w e s)) :
    ∀ᶠ z in 𝓝 s, active W t (y,sectionAt w e z) := by
  apply eventually_all.mpr
  intro i
  let g := (t i)⁻¹
  let a := (JSP1038.diagonal g).2
  have c : Continuous (fun z => W.w (g • Adelic.mk U (y,sectionAt w e z))) := by
    have k := (r ((JSP1038.diagonal g).1 * y) (perm g⁻¹ e)).continuous.comp
      (position_smooth w a e).continuous
    refine k.congr ?_
    intro z
    have b : tag (a * sectionAt w e z) = perm g⁻¹ e := by
      simpa only [inv_inv,tag_section] using perm_eval g⁻¹ (sectionAt w e z)
    simp only [Function.comp_apply,← b,cutoff_rep,act_mk]
    rfl
  exact c.continuousAt.eventually_ne (h i)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.active_rep
#print axioms JSP1038.Flat.Triangle.active_open
