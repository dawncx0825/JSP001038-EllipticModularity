import HeightGerm
import HeightClipped

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)



local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

variable {j : ℕ}

theorem smooth_shift_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : E → Coeff E j) (h : ContDiff ℝ ∞ a)
    (f : ℝ → E → E) (k : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : (E × ℝ) × E =>
      (a (p.1.1 + f p.1.2 p.2)).compContinuousLinearMap (fderiv ℝ (f p.1.2) p.2)) := by
  let L := fun z : (E × ℝ) × E => f z.1.2
  have q : ContDiff ℝ ∞ (Function.uncurry L) :=
    k.comp (f := fun t : ((E × ℝ) × E) × E => (t.1.1.2,t.2))
      (contDiff_fst.fst.snd.prodMk contDiff_snd)
  have d : ContDiff ℝ ∞ (fun p : (E × ℝ) × E => fderiv ℝ (L p) p.2) :=
    q.fderiv contDiff_snd (by simp)
  have m : ContDiff ℝ ∞ (fun p : (E × ℝ) × E => f p.1.2 p.2) :=
    k.comp (f := fun p : (E × ℝ) × E => (p.1.2,p.2)) (contDiff_fst.snd.prodMk contDiff_snd)
  exact Domain.smooth_comp.comp ((h.comp (contDiff_fst.fst.add m)).prodMk d)

def shifted (a : (domain w).forms j) (p : Space w × ℝ) (v : Space w) :=
  (a.val (p.1 + increment w p.2 v)).compContinuousLinearMap
    (fderiv ℝ (increment w p.2) v)

theorem shifted_smooth (a : (domain w).forms j) :
    ContDiff ℝ ∞ (Function.uncurry (shifted w a)) := by
  have k : ContDiff ℝ ∞ a.val :=
    contDiff_iff_contDiffAt.mpr fun s => a.property.1 s (Set.mem_univ _)
  exact smooth_shift_aux a.val k _ (increment_smooth w)

theorem shifted_germ (S : EndData U) (n : ℕ) (y : Gf K) (e : Tag K) (s : Space w)
    (h : Adelic.mk U (panel w y e s) ∈ stripSet S) :
    ∃ b ∈ Set.Icc (-1 : ℝ) 2,
      fderiv ℝ (clipAt w S n y e) s = fderiv ℝ (increment w b) 0 ∧
      ∀ a : (domain w).forms j,
      ((clipChange w S n y e).pull j a).val =ᶠ[𝓝 s]
        (fun z => shifted w a (clipAt w S n y e s,b) (z-s)) := by
  obtain ⟨b,k,t⟩ := clip_germ w S n y e s h
  have q : clipAt w S n y e =ᶠ[𝓝 s] fun z => clipAt w S n y e s + increment w b (z-s) := t
  refine ⟨b,k,?_,fun a => ?_⟩
  · rw [q.fderiv_eq,fderiv_const_add,fderiv_comp_sub,sub_self]
  filter_upwards [eventually_eventually_nhds.mpr q] with z hz
  have g : clipAt w S n y e =ᶠ[𝓝 z] fun v => clipAt w S n y e s + increment w b (v-s) := hz
  rw [Domain.Change.pull_eval _ _ (show z ∈ (domain w).U from Set.mem_univ _)]
  change (a.val (clipAt w S n y e z)).compContinuousLinearMap
    (fderiv ℝ (clipAt w S n y e) z) = _
  rw [g.fderiv_eq,g.eq_of_nhds,fderiv_const_add,fderiv_comp_sub]
  rfl

end JSP1038.Siegel
#print axioms JSP1038.Siegel.shifted_smooth
#print axioms JSP1038.Siegel.shifted_germ
