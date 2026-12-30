import CuspClip

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)

variable (S : EndData U) (n : ℕ) (y : Gf K) (e : Tag K)

def panel (s : Space w) : G K := (y, sectionAt w e s)

theorem panel_cont : Continuous (panel w y e) :=
  continuous_const.prodMk (section_cont w e)

theorem peak_smooth (g : RationalGroup K) :
    ContDiff ℝ ∞ (fun s => peak U (JSP1038.diagonal g * panel w y e s)) := by
  unfold peak altitude
  simp only [Prod.fst_mul,Prod.snd_mul,panel]
  apply ContDiff.div_const
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.sum
  intro v _
  apply ContDiff.mul contDiff_const
  let a := (JSP1038.diagonal g).2
  have q : ContDiff ℝ ∞ (fun s => (transform w a e v s).det) := by
    simp only [det_fin_two]
    exact ((transformed w a e v 0 0).mul (transformed w a e v 1 1)).sub
      ((transformed w a e v 0 1).mul (transformed w a e v 1 0))
  have p (s) := eval_det v (a * sectionAt w e s)
  exact ((q.norm ℝ p).log (fun s => norm_ne_zero_iff.mpr (p s))).sub
    (((form_smooth w a e v 0 0).norm ℝ (fun s => pos00 (p s))).log
      (fun s => norm_ne_zero_iff.mpr (pos00 (p s))))

def clipAt (s : Space w) := clip w S n (Adelic.mk U (panel w y e s))

theorem clipAt_local (s : Space w) :
    ∃ g : RationalGroup K, ∀ᶠ t in 𝓝 s, ∀ j,
      clipAt w S j y e t =
        motion w g⁻¹ (trim w S j (JSP1038.diagonal g * panel w y e t)) := by
  obtain ⟨g,h⟩ := reaches_strip S (Adelic.mk U (panel w y e s))
  have c : Continuous (fun t => g • Adelic.mk U (panel w y e t)) :=
    (continuous_const_smul g).comp (continuous_quot_mk.comp (panel_cont w y e))
  refine ⟨g,?_⟩
  filter_upwards [c.continuousAt.eventually ((strip_open S).eventually_mem h)] with t ht
  exact fun j => clip_any w S j g ht

theorem clipAt_smooth : ContDiff ℝ ∞ (clipAt w S n y e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  obtain ⟨g,h⟩ := clipAt_local w S y e s
  have a := (peak_smooth (U := U) w y e g).sub (contDiff_const (c := S.H+n))
  have p := (Real.smoothTransition.contDiff.comp a).mul a
  have q := (act_smooth w (JSP1038.diagonal g⁻¹).2).comp ((retract_smooth w).comp
    (p.prodMk (position_smooth w (JSP1038.diagonal g).2 e)))
  exact q.contDiffAt.congr_of_eventuallyEq (h.mono fun t ht => ht n)

theorem clipAt_id (s : Space w) :
    ∀ᶠ j : ℕ in atTop, clipAt w S j y e =ᶠ[𝓝 s] id := by
  obtain ⟨g,h⟩ := clipAt_local w S y e s
  have p := (peak_smooth (U := U) w y e g).continuous
  obtain ⟨m,b⟩ := exists_nat_gt (peak U (JSP1038.diagonal g * panel w y e s) - S.H)
  filter_upwards [eventually_ge_atTop m] with j hj
  have a : peak U (JSP1038.diagonal g * panel w y e s) < S.H + j :=
    by linarith [show (m : ℝ) ≤ j by exact_mod_cast hj]
  filter_upwards [h,p.continuousAt.eventually (gt_mem_nhds a)] with t ht k
  rw [ht j,trim_low w S j _ (le_of_lt k)]
  rw [Prod.snd_mul,← act_eval]
  change motion w g⁻¹ (motion w g (position w (sectionAt w e t))) = t
  rw [pos_section]
  rw [← motion_mul,inv_mul_cancel,motion_one]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.peak_smooth
#print axioms JSP1038.Siegel.clipAt_smooth
#print axioms JSP1038.Siegel.clipAt_id
