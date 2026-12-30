import SiegelFinite
import JSP1038.SmallLevel
import Mathlib.NumberTheory.NumberField.ProductFormula

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 290000
variable {K : Type} [Field K] [NumberField K]

open JSP1038.Congruence
theorem finite_le {S : Set (AF K)} (hs : IsCompact S) (x : K)
    (h : ∀ n : ℕ, algebraMap K (AF K) (x^n) ∈ S) (w : FinitePlace K) :
    w x ≤ 1 := by
  obtain ⟨C,b⟩ := hs.exists_bound_of_continuousOn (component_cont w.maximalIdeal).continuousOn
  by_contra! k
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt C k
  have r : w (x^n) ≤ C := by
    rw [← FinitePlace.norm_embedding_eq]
    exact b (algebraMap K (AF K) (x^n)) (h n)
  rw [map_pow] at r
  exact l.not_ge r

theorem compact_unit {S : Set (AF K)} (hs : IsCompact S) (x y : K) (e : x*y = 1)
    (h : ∀ n : ℕ, algebraMap K (AF K) (x^n) ∈ S)
    (k : ∀ n : ℕ, algebraMap K (AF K) (y^n) ∈ S) :
    ∏ v : InfinitePlace K, v x ^ v.mult = 1 := by
  have p (w : FinitePlace K) : w x = 1 := by
    have l : w x * w y = 1 := by rw [← map_mul,e,map_one]
    exact le_antisymm (finite_le hs x h w) (l.symm.le.trans
      (mul_le_of_le_one_right (w.val.nonneg x) (finite_le hs y k w)))
  have m : (∏ᶠ w : FinitePlace K, w x) = 1 := by
    rw [show (fun w : FinitePlace K => w x) = fun _ => (1:ℝ) from funext p,finprod_one]
  have e' := prod_abs_eq_one (show x ≠ 0 by intro z; simp [z] at e)
  rwa [m,mul_one] at e'

end JSP1038.Siegel
#print axioms JSP1038.Siegel.finite_le
#print axioms JSP1038.Siegel.compact_unit
