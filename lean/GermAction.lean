import LocalGerm
import SinglePlace

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Filter Topology Matrix
open scoped ContDiff Classical
set_option maxHeartbeats 3300000
variable {K : Type} [Field K] [NumberField K]

theorem mixed_product (a b : Gi K) : mixedGL (a*b) = mixedGL a * mixedGL b := by
  unfold mixedGL
  rw [slice_product,map_mul,map_mul]

def mulChart (a : Gi K) (y : Mixed K) : Mixed K := (mixedGL a).val * Matrix.of y

theorem smooth_mulChart (a : Gi K) : ContDiff ℝ ∞ (mulChart a) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [mulChart,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply]
  fun_prop

theorem smooth_shift {f : Gi K → ℂ} (h : SmoothScalar f) (a : Gi K) :
    SmoothScalar (fun x => f (a*x)) := by
  obtain ⟨Φ,p,e⟩ := h
  refine ⟨Φ ∘ mulChart a,p.comp (smooth_mulChart a).contDiffOn ?_,?_⟩
  · intro x hx
    change IsUnit ((mixedGL a).val * Matrix.of x).det
    rw [det_mul]
    exact (mixed_regular a : IsUnit (mixedGL a).val.det).mul hx
  · intro x
    exact (e (a*x)).trans (congrArg (fun z : GL (Fin 2) (AutomorphicRepresentation.InfiniteAdeleSpace K) => Φ z.val) (mixed_product a x))

theorem germ_left {f : Gi K → ℂ} (h : germ f) (a : Gi K) :
    germ (fun x => f (a*x)) := by
  intro x
  obtain ⟨u,p,e⟩ := h (a*x)
  exact ⟨_,smooth_shift p a,((continuous_const.mul continuous_id).tendsto x).eventually e⟩

theorem germ_add {f g : Gi K → ℂ} (a : germ f) (b : germ g) : germ (f+g) := by
  intro x
  obtain ⟨u,⟨F,p,e⟩,hu⟩ := a x
  obtain ⟨v,⟨G,q,d⟩,hv⟩ := b x
  refine ⟨u+v,⟨F+G,p.add q,fun z => congrArg₂ (· + ·) (e z) (d z)⟩,?_⟩
  filter_upwards [hu,hv] with y hy hz
  exact congrArg₂ (· + ·) hy hz

theorem germ_const (c : ℂ) : germ (fun _ : Gi K => c) :=
  germ_of_smooth ⟨fun _ => c,contDiffOn_const,fun _ => rfl⟩

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.germ_left
#print axioms JSP1038.Direct.Directions.germ_add
#print axioms JSP1038.Direct.Directions.germ_const
