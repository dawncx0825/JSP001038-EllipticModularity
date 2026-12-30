import SiegelRows
import SiegelDiscrete

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K]

def admissible (S : Set (AF K)) (B : ℝ) (g : RationalGroup K) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ j, line g j ∈ bounded S (B*r)) ∧
    (∀ j, line g⁻¹ j ∈ bounded S (B*r⁻¹))

theorem admissible_bounds {S : Set (AF K)} (hs : IsCompact S) {B : ℝ} (hb : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ g : RationalGroup K, ∀ r : ℝ, 0 < r →
      (∀ j, line g j ∈ bounded S (B*r)) → (∀ j, line g⁻¹ j ∈ bounded S (B*r⁻¹)) →
      r ≤ D ∧ r⁻¹ ≤ D := by
  obtain ⟨ε,hε,k⟩ := uniform_lower hs
  refine ⟨B/ε,div_pos hb hε,fun g r hr a b => ?_⟩
  obtain ⟨j,hj⟩ := row_nonzero g
  obtain ⟨i,hi⟩ := row_nonzero g⁻¹
  have u := k _ _ (a j) hj
  have v := k _ _ (b i) hi
  rw [← div_eq_mul_inv,le_div_iff₀ hr] at v
  constructor
  · exact (le_div_iff₀ hε).mpr (by rwa [mul_comm])
  · rw [inv_le_iff_one_le_mul₀ hr,div_mul_eq_mul_div,le_div_iff₀ hε,one_mul]
    exact u

theorem finite_lines {S : Set (AF K)} (hs : IsCompact S) {B : ℝ} (hb : 0 < B) :
    ∃ T : Set (Fin 2 → K), T.Finite ∧ ∀ g, admissible S B g → line g ∈ T ∧ line g⁻¹ ∈ T := by
  obtain ⟨D,_,k⟩ := admissible_bounds hs hb
  refine ⟨_,Set.Finite.pi (fun _ : Fin 2 => bounded_finite hs (B*D)),?_⟩
  rintro g ⟨r,hr,a,b⟩
  obtain ⟨u,v⟩ := k g r hr a b
  exact ⟨fun i _ => ⟨(a i).1,fun w => ((a i).2 w).trans (mul_le_mul_of_nonneg_left u hb.le)⟩,
    fun i _ => ⟨(b i).1,fun w => ((b i).2 w).trans (mul_le_mul_of_nonneg_left v hb.le)⟩⟩

end JSP1038.Siegel
#print axioms JSP1038.Siegel.admissible_bounds
#print axioms JSP1038.Siegel.finite_lines
