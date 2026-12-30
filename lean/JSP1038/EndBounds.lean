import JSP1038.AdelicForms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A quantitative sufficient estimate on a truncated cusp. -/
noncomputable section
namespace JSP1038
open Filter Topology MeasureTheory Set

def TailBound {E : Type} [NormedAddCommGroup E] (f : ℝ → E) :=
  ∃ C : ℝ, ∀ᶠ t in atTop, ‖f t‖ ≤ C * Real.exp (-t)

namespace TailBound
variable {E : Type} [NormedAddCommGroup E] {f : ℝ → E}

theorem limit (h : TailBound f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := h
  exact squeeze_zero_norm' h (by simpa using
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C))

theorem integrable (h : TailBound f) (hc : Continuous f) (t : ℝ) :
    IntegrableOn f (Ioi t) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hi : IntegrableOn f (Ioi T) := by
    apply ((integrableOn_exp_neg_Ioi T).const_mul C).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hT x hx.le
  exact ((hc.integrableOn_Icc (a := t) (b := T)).union hi).mono_set fun x hx => by
    rcases le_or_gt x T with e|e
    · exact Or.inl ⟨hx.le,e⟩
    · exact Or.inr e

end TailBound

namespace Slab
variable {S : Slab}

structure TraceBounds (S : Slab) (b : S.W) where
  radial : ℝ → S.E
  cont : Continuous radial
  bound : TailBound radial
  closed : ∀ᶠ t in atTop, HasDerivAt (fun u => S.tangential u b) (S.D (radial t)) t
  boundary : TailBound (fun t => S.tangential t b)
  extend : S.W
  trace : ∀ᶠ t in atTop, S.lower t extend = Ends.primitive radial t
  commute : ∀ᶠ t in atTop, S.tangential t (S.d extend) = S.D (S.lower t extend)

def TraceBounds.ends {b : S.W} (H : S.TraceBounds b) : S.EndData b :=
  ⟨H.radial,H.cont,H.bound.integrable H.cont,H.closed,H.boundary.limit,H.extend,H.trace,H.commute⟩

theorem flux_decay (a : S.W) (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ v,
    ‖S.flux t a v‖ ≤ C * Real.exp (-t) * ‖v‖) :
    Tendsto (fun t => S.flux t a) atTop (𝓝 0) := by
  apply TailBound.limit
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [h] with t e
  exact (S.flux t a).opNorm_le_bound (mul_nonneg hC (Real.exp_pos _).le) e

end Slab
end JSP1038
