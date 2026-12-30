import SiegelReduction
import GaussianModel.Ramanujan.Automorphic.FundamentalDomain

noncomputable section
namespace JSP1038.Fiber
open Adelic Siegel Matrix NumberField MeasureTheory Filter Topology
open RamanujanBound.Cusp RamanujanBound.Statement
open scoped Classical MatrixGroups
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K]
variable (D : Domain 2 K) (x : G K)

def Left (f : G K → ℂ) := ∀ γ y, f (JSP1038.diagonal γ * y) = f y
def sample (u : D.set) : G K := divide u.val.toGL * x

theorem sample_cont : Continuous (sample D x) :=
  (divide_cont.comp (SpecialLinearGroup.continuous_toGL.comp continuous_subtype_val)).mul_const x

def mean (f : G K → ℂ) : ℂ := ∫ u, f (sample D x u) ∂D.measure

variable {f : G K → ℂ}

theorem at_point (h : Left f) (c : Continuous f)
    (z : ∀ᵐ u ∂D.measure, f (sample D x u) = 0) : f x = 0 := by
  obtain ⟨g,rfl⟩ := divide_onto x
  apply D.eq_zero_of_ae (φ := f ∘ divide) (g := g) (c.comp divide_cont)
  · intro γ a
    simp only [Function.comp_apply,map_mul,divide_global,h γ]
  · simpa only [Function.comp_apply,map_mul,sample] using z

def Special (h : G K) := ∃ a : AdelicSpecialLinear 2 K, divide a.toGL = h

theorem conjugate_special {h : G K} (a : Special h) :
    ∃ s : AdelicSpecialLinear 2 K, divide s.toGL * x = x * h := by
  obtain ⟨v,rfl⟩ := a
  obtain ⟨g,rfl⟩ := divide_onto x
  let b := g * v.toGL * g⁻¹
  have k : b.val.det = 1 := by
    change (g.val * v.val * (g⁻¹).val).det = _
    rw [det_mul,det_mul,v.property,mul_one,← det_mul,show g.val * (g⁻¹).val = 1 from g.val_inv,det_one]
  let s : AdelicSpecialLinear 2 K := ⟨b.val,k⟩
  have e : s.toGL = b := Units.ext rfl
  refine ⟨s,?_⟩
  rw [e,← map_mul,show b*g = g*v.toGL from inv_mul_cancel_right _ _,map_mul]

theorem translate {h : G K} (a : Special h) (l : Left f) :
    mean D x (fun y => f (y*h)) = mean D x f := by
  obtain ⟨s,e⟩ := conjugate_special x a
  have m := D.measurePreserving s⁻¹
  have q := m.integral_comp (MeasurableEquiv.smul s⁻¹).measurableEmbedding
    (fun u => f (sample D x u))
  refine Eq.trans ?_ q
  apply integral_congr_ae
  filter_upwards with u
  have p := D.apply_point (φ := fun v => f (divide v * x)) (g := 1)
    (fun γ z => by rw [map_mul,divide_global,mul_assoc,l γ]) (u.val * s)
  simp only [mul_one] at p
  simp only [Domain.smul_def,inv_inv,sample]
  rw [p,map_mul,map_mul,mul_assoc,mul_assoc,e]

end JSP1038.Fiber
#print axioms JSP1038.Fiber.at_point
#print axioms JSP1038.Fiber.conjugate_special
#print axioms JSP1038.Fiber.translate
