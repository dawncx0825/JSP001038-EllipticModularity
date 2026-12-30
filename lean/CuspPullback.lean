import CuspChange
import CuspInterchange
import JSP1038.GradedSections

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)

open Adelic.Sections
variable (S : EndData U) (n : ℕ) {k : ℕ}

def crop (a : sectionRep U ((archComplex w).X k)) :
    sectionRep U ((archComplex w).X k) :=
  ⟨fun y e => (clipChange w S n y e).pull k (a.val y e), by
    intro y z h
    funext e
    refine (congrArg (fun u : (archComplex w).X k =>
      (clipChange w S n y e).pull k (u e)) (a.property y z h)).trans ?_
    have m : clipChange w S n y e = clipChange w S n z e := by
      unfold clipChange
      congr 1
      exact clipAt_right w S n h e
    exact congrArg (fun T : Domain.Change (domain w) => T.pull k (a.val z e)) m⟩

theorem crop_action (a : sectionRep U ((archComplex w).X k)) (g : RationalGroup K) :
    (sectionRep U ((archComplex w).X k)).ρ g (crop w S n a) =
      crop w S n ((sectionRep U ((archComplex w).X k)).ρ g a) := by
  apply Subtype.ext
  funext y e
  exact Domain.Change.pull_interchange (clipChange w S n y e)
    (clipChange w S n ((JSP1038.diagonal g⁻¹).1*y) (perm g e))
    ((coords w).change g) (clipAt_left w S n g y e)
    (a.val ((JSP1038.diagonal g⁻¹).1*y) (perm g e))

def shrink (u : (archComplex w).Total U) : (archComplex w).Total U :=
  fun j => ⟨crop w S n (u j).val,fun g =>
    (crop_action w S n _ g).trans (congrArg (crop w S n) ((u j).property g))⟩

theorem shrink_diff (u : (archComplex w).Total U) :
    (archComplex w).diff U (shrink w S n u) = shrink w S n ((archComplex w).diff U u) := by
  funext j
  apply Subtype.ext
  apply Subtype.ext
  funext y e
  cases j with
  | zero => exact (map_zero ((clipChange w S n y e).pull 0)).symm
  | succ j => exact (clipChange w S n y e).pull_d ((u j).val.val y e)

theorem shrink_eq (u : (archComplex w).Total U) (j : ℕ) (y : Gf K) (e : Tag K)
    (s : Space w) : ∀ᶠ i : ℕ in atTop,
      (((archComplex w).evaluate j (shrink w S i u) y) e).val s =
        (((archComplex w).evaluate j u y) e).val s :=
  pull_identity w S y e ((u j).val.val y e) s

end JSP1038.Siegel
#print axioms JSP1038.Siegel.crop_action
#print axioms JSP1038.Siegel.shrink_diff
#print axioms JSP1038.Siegel.shrink_eq
