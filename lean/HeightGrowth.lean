import HeightLinear
import HeightSmooth

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)



local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

open Decay
variable (S : EndData U) (y : Gf K) {I : Type} (T : Scale I) (x : I → Gi K)
    (h : ∀ i, inside S y (x i) (T.t i))

include h in
theorem forward_growth :
    T.grows (fun i => forward w (x i)) := by
  obtain ⟨P,k,q⟩ := normalize_strip (enlarged_pos S.pos) w
  choose z m e using fun i => q (x i) (h i).2.2.1 _ (T.lower i) (h i).2.2.2
  have a : T.grows (fun i => dilation w (T.t i)) :=
    T.time.mono fun i => (dilation_le w (T.lower i)).trans (Real.le_norm_self _)
  have d := a.comp (T.compact k _ (forward_cont w).continuousOn m)
  simp only [e,forward_raise,fun i => Real.exp_log (T.positive i)]
  exact d

include h in
theorem inverse_growth (n : I → ℕ) :
    T.grows (fun i => inverse w (sectionAt w (tag (x i))
      (clipAt w S (n i) y (tag (x i)) (position w (x i))))) := by
  obtain ⟨P,k,q⟩ := normalize_clip w S y
  choose z m e using fun i => q (n i) _ _ (h i)
  have a := T.compact k _ (inverse_cont w).continuousOn m
  have b : T.grows (fun i => dilation w (Real.exp (-depth S y (n i) (x i) (T.t i)))) :=
    T.bounded (B := 1) fun i => dilation_neg w (le_max_left _ _)
  simp only [e,inverse_raise]
  exact a.comp b

end JSP1038.Siegel
#print axioms JSP1038.Siegel.forward_growth
#print axioms JSP1038.Siegel.inverse_growth
