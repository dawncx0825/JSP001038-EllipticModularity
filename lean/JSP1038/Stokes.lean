import JSP1038.Ends
import Mathlib.Analysis.Complex.Basic

/-! Stokes on truncations. The Stokes identities are for arbitrary primitives
and closed partners. No vanishing of the infinite-volume pairing is assumed.
The signed boundary integral with a primitive in the second slot includes
the Koszul sign. W can be the total space of differential forms. -/
noncomputable section
namespace JSP1038
open MeasureTheory Filter Set
open scoped Topology

structure Slab where
  W : Type
  [add : AddCommGroup W]
  [modC : Module ℂ W]
  E : Type
  [addE : NormedAddCommGroup E]
  [modE : NormedSpace ℝ E]
  [completeE : CompleteSpace E]
  F : Type
  [addF : NormedAddCommGroup F]
  [modF : NormedSpace ℝ F]
  [completeF : CompleteSpace F]
  d : Module.End ℂ W
  dd : ∀ v, d (d v) = 0
  D : E →L[ℝ] F
  tangential : ℝ → W →+ F
  integral : ℝ → W → W →ₗ[ℂ] ℂ
  boundary : ℝ → W → F → ℂ
  zero : ∀ t θ, boundary t θ 0 = 0
  flux : ℝ → W → E →L[ℝ] ℂ
  lower : ℝ → W → E
  first : ∀ θ b, d b = 0 → ∀ᶠ t in atTop,
    integral t (d θ) b = boundary t θ (tangential t b)
  second : ∀ a w, d a = 0 → ∀ᶠ t in atTop,
    integral t a (d w) = flux t a (lower t w)

attribute [instance] Slab.add Slab.modC Slab.addE Slab.modE Slab.completeE
  Slab.addF Slab.modF Slab.completeF

namespace Slab
variable (S : Slab)

/-- Only end data for the dual form. The extension w is a cutoff primitive,
specified by its trace at large height, not by any integral identity. -/
structure EndData (b : S.W) where
  radial : ℝ → S.E
  cont : Continuous radial
  integrable : ∀ t, IntegrableOn radial (Ioi t)
  closed : ∀ᶠ t in atTop, HasDerivAt (fun u => S.tangential u b) (S.D (radial t)) t
  decay : Tendsto (fun t => S.tangential t b) atTop (𝓝 0)
  cutoff : S.W
  trace : ∀ᶠ t in atTop, S.lower t cutoff = Ends.primitive radial t
  commute : ∀ᶠ t in atTop, S.tangential t (S.d cutoff) = S.D (S.lower t cutoff)

variable {S} {a b : S.W}

theorem EndData.vanish (h : S.EndData b) :
    ∀ᶠ t in atTop, S.tangential t (b - S.d h.cutoff) = 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h.closed
  filter_upwards [h.trace,h.commute,eventually_ge_atTop T] with t e c ht
  rw [map_sub,c,e,Ends.tangential S.D (h.integrable t)
    (fun u hu => hT u (ht.trans hu)) h.decay,sub_self]

theorem exact_zero (h : S.EndData b) (ha : S.d a = 0) (hb : S.d b = 0)
    (rapid : Tendsto (fun t => S.flux t a) atTop (𝓝 0))
    (ex : a ∈ LinearMap.range S.d) :
    Tendsto (fun t => S.integral t a b) atTop (𝓝 0) := by
  obtain ⟨θ,rfl⟩ := ex
  have hc : S.d (b - S.d h.cutoff) = 0 := by rw [map_sub,hb,S.dd,sub_zero]
  have hl : Tendsto (fun t => S.flux t (S.d θ) (Ends.primitive h.radial t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun t => (S.flux t (S.d θ)).le_opNorm (Ends.primitive h.radial t))
    simpa using rapid.norm.mul (Ends.decay h.radial).norm
  apply hl.congr'
  filter_upwards [S.first θ _ hc,S.second _ h.cutoff ha,h.trace,h.vanish] with t e f g k
  rw [map_sub,k,S.zero,sub_eq_zero] at e
  exact (e.trans (f.trans (congrArg (S.flux t (S.d θ)) g))).symm

theorem stokes (h : S.EndData b) (ha : S.d a = 0) (hb : S.d b = 0)
    (rapid : Tendsto (fun t => S.flux t a) atTop (𝓝 0))
    {l : ℂ} (limit : Tendsto (fun t => S.integral t a b) atTop (𝓝 l))
    (ex : a ∈ LinearMap.range S.d) : l = 0 :=
  tendsto_nhds_unique limit (exact_zero h ha hb rapid ex)
end Slab
end JSP1038
