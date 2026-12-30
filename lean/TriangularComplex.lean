import TriangularDerivatives
import TriangularAction
import FlatComplex

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

theorem position_smooth (g : Gi K) (e : Tag K) :
    ContDiff ℝ ∞ (fun s : Space w => position w (g * sectionAt w e s)) := by
  have a := len_smooth w g e w
  have p (s : Space w) : len (transform w g e w s) ≠ 0 := (size_pos w _).ne'
  have b (v : InfinitePlace K) :
      ContDiff ℝ ∞ (fun s : Space w => off (transform w g e v s) /
        (len (transform w g e w s) : ℂ)) :=
    by
      simp only [div_eq_mul_inv,← Complex.ofReal_inv]
      exact (off_smooth w g e v).mul (Complex.ofRealCLM.contDiff.comp (a.inv p))
  unfold position
  refine ContDiff.prodMk (contDiff_pi.mpr fun v => ?_)
    (.prodMk (contDiff_pi.mpr fun v => ?_)
      (.prodMk (contDiff_pi.mpr fun v => ?_) (contDiff_pi.mpr fun v => ?_)))
  · exact ((len_smooth w g e v.val).div a p).log
      (fun s => div_ne_zero (len_pos (Adelic.eval_det _ (g * sectionAt w e s))).ne' (p s))
  · exact ((height_smooth w g e v).div a p).log
      (fun s => div_ne_zero (height_pos (Adelic.eval_det _ (g * sectionAt w e s))).ne' (p s))
  · exact Complex.reCLM.contDiff.comp (b v)
  · exact Complex.imCLM.contDiff.comp (b v.val)

def coords : Coordinates K (domain w) (Tag K) where
  tag := tag
  pos := position w
  mem _ := Set.mem_univ _
  onto i y _ := ⟨sectionAt w i y,tag_section w i y,pos_section w i y⟩
  signs _ _ h := Subtype.ext (funext h)
  separate _ _ h := congrFun (congrArg Subtype.val h)
  perm := perm
  change γ :=
    { f := fun s => position w ((JSP1038.diagonal γ⁻¹).2 * sectionAt w (tag 1) s)
      maps := fun _ _ => Set.mem_univ _
      sm := fun _ _ => (position_smooth w _ _).contDiffAt }
  tag_left := perm_eval
  pos_left γ x := position_transport w (JSP1038.diagonal γ⁻¹).2 x (tag 1)

def archComplex : Adelic.Sections.ArchComplex K := (coords w).complex

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.coords
#print axioms JSP1038.Flat.Triangle.archComplex
