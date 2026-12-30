import FlatComposition
import FlatExact
import JSP1038.FiniteSections

noncomputable section
namespace JSP1038.Flat
open CategoryTheory Adelic Adelic.Sections
open scoped Classical
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Coordinates (K : Type) [Field K] [NumberField K] (C : Domain E) (I : Type) where
  tag : Gi K → I
  pos : Gi K → E
  mem : ∀ x, pos x ∈ C.U
  onto : ∀ i y, y ∈ C.U → ∃ x, tag x = i ∧ pos x = y
  signs : ∀ x y, (∀ u, Gram.orient u x = Gram.orient u y) → tag x = tag y
  separate : ∀ x y, tag x = tag y → ∀ u, Gram.orient u x = Gram.orient u y
  perm : RationalGroup K → I → I
  change : RationalGroup K → Domain.Change C
  tag_left : ∀ γ x, tag ((diagonal γ⁻¹).2 * x) = perm γ (tag x)
  pos_left : ∀ γ x, pos ((diagonal γ⁻¹).2 * x) = (change γ).f (pos x)

namespace Coordinates
variable {I : Type} {C : Domain E} (P : Coordinates K C I)

theorem all_tags (i : I) : ∃ x, P.tag x = i := by
  obtain ⟨x,h,_⟩ := P.onto i _ C.origin
  exact ⟨x,h⟩

theorem perm_one (i : I) : P.perm 1 i = i := by
  obtain ⟨x,rfl⟩ := P.all_tags i
  rw [← P.tag_left,inv_one,diag_one,Prod.snd_one,one_mul]

theorem perm_mul (γ δ : RationalGroup K) (i : I) :
    P.perm (γ*δ) i = P.perm δ (P.perm γ i) := by
  obtain ⟨x,rfl⟩ := P.all_tags i
  rw [← P.tag_left,← P.tag_left,← P.tag_left,mul_inv_rev,diag_mul,Prod.snd_mul,mul_assoc]



theorem change_one (y : E) (hy : y ∈ C.U) : (P.change 1).f y = y := by
  obtain ⟨x,_,rfl⟩ := P.onto (P.tag 1) y hy
  rw [← P.pos_left,inv_one,diag_one,Prod.snd_one,one_mul]

theorem change_mul (γ δ : RationalGroup K) (y : E) (hy : y ∈ C.U) :
    (P.change (γ*δ)).f y = (P.change δ).f ((P.change γ).f y) := by
  obtain ⟨x,_,rfl⟩ := P.onto (P.tag 1) y hy
  rw [← P.pos_left,← P.pos_left,← P.pos_left,mul_inv_rev,diag_mul,Prod.snd_mul,mul_assoc]

variable [FiniteDimensional ℝ E]

def rho (n : ℕ) : Representation ℂ (RationalGroup K) (I → C.forms n) where
  toFun γ := { toFun := fun a i => (P.change γ).pull n (a (P.perm γ i))
               map_add' := fun _ _ => funext fun _ => map_add _ _ _
               map_smul' := fun c a => funext fun i => map_smul ((P.change γ).pull n) c (a (P.perm γ i)) }
  map_one' := by
    apply LinearMap.ext
    intro a
    funext i
    change (P.change 1).pull n (a (P.perm 1 i)) = a i
    rw [P.perm_one]
    exact (P.change 1).pull_one P.change_one _
  map_mul' γ δ := by
    apply LinearMap.ext
    intro a
    funext i
    change (P.change (γ*δ)).pull n (a (P.perm (γ*δ) i)) =
      (P.change γ).pull n ((P.change δ).pull n (a (P.perm δ (P.perm γ i))))
    rw [P.perm_mul]
    exact ((P.change γ).pull_mul _ _ (P.change_mul γ δ) _).symm

end Coordinates
end JSP1038.Flat
#print axioms JSP1038.Flat.Coordinates.rho
