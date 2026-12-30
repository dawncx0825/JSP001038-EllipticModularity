import CentralFlow

noncomputable section
namespace JSP1038.Direct
open Filter Topology
variable {K : Type} [Field K] [NumberField K]

theorem continuous_slices (U : Level K) (F : G K → ℝ)
    (h : ∀ y, Continuous (fun x => F (y,x)))
    (fixed : ∀ y g, g ∈ U.val → ∀ x, F (y*g,x) = F (y,x)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  have a : ContinuousAt (fun w : G K => z.1⁻¹ * w.1) z :=
    (continuous_const.mul continuous_fst).continuousAt
  have t : ∀ᶠ w : G K in 𝓝 z, z.1⁻¹ * w.1 ∈ U.val :=
    a (U.property.1.mem_nhds (by simp))
  apply ((h z.1).comp (continuous_snd (X := Gf K))).continuousAt.congr
  filter_upwards [t] with w hw
  exact (show F (w.1,w.2) = F (z.1,w.2) from by
    simpa only [mul_inv_cancel_left] using fixed z.1 _ hw w.2).symm

end JSP1038.Direct
#print axioms JSP1038.Direct.continuous_slices
