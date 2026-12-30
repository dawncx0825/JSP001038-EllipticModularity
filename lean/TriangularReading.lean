import TriangularTransport

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

variable {n : ℕ}

abbrev Family (n : ℕ) := Tag K → (domain w).forms n

def readAt (n : ℕ) : Family w n →ₗ[ℂ] Gi K → Coeff (Space w) n where
  toFun a g := ((a (tag g)).val (position w g)).compContinuousLinearMap (forward w g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recoverAt (a : Family w n) (g : Gi K) :
    (readAt w n a g).compContinuousLinearMap (inverse w g) =
    (a (tag g)).val (position w g) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (a (tag g)).val (position w g)
    (((forward w g).comp (inverse w g)) ∘ v) = _
  rw [forward_inverse]
  rfl

theorem recoverSection (a : Family w n) (e : Tag K) (s : Space w) :
    (readAt w n a (sectionAt w e s)).compContinuousLinearMap (inverse w (sectionAt w e s)) =
    (a e).val s := by
  rw [recoverAt,tag_section,pos_section]

theorem faithful (n : ℕ) : Function.Injective (readAt w n) := by
  intro a b eq
  funext e
  apply Subtype.ext
  funext s
  rw [← recoverSection w a,← recoverSection w b,eq]

theorem pull (γ : RationalGroup K) (a : Family w n) (x : Gi K) :
    readAt w n (((coords w).rho n) γ a) x =
    readAt w n a ((JSP1038.diagonal γ⁻¹).2 * x) := by
  let g := (JSP1038.diagonal γ⁻¹).2
  let T := (coords w).change γ
  change ((T.pull n (a (perm γ (tag x)))).val (position w x)).compContinuousLinearMap
    (forward w x) = ((a (tag (g*x))).val (position w (g*x))).compContinuousLinearMap
      (forward w (g*x))
  have k : tag (g*x) = perm γ (tag x) := perm_eval γ x
  rw [T.pull_eval _ (show position w x ∈ (domain w).U from Set.mem_univ _), k,← act_eval]
  have m : forward w (g*x) = (push w g (position w x)).comp (forward w x) := by
    rw [forward,push_mul,act_eval,mul_one]; rfl
  rw [m]
  exact ContinuousAlternatingMap.ext fun _ => rfl

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.recoverAt
#print axioms JSP1038.Flat.Triangle.faithful
#print axioms JSP1038.Flat.Triangle.pull
