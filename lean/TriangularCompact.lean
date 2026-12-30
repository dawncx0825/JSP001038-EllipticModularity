import TriangularHeight

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent
open scoped Classical ComplexConjugate ContDiff
set_option maxHeartbeats 1950000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)

open Topology
variable (U : Level K)

theorem tags_finite : Finite (Tag K) := by
  let : Finite Gram.Signs := (Set.finite_singleton (-1 : ℂ)).insert 1 |>.to_subtype
  let F (e : Tag K) (v : InfinitePlace K) : Gram.Signs := ⟨e.val v,by
    obtain ⟨x,h⟩ := e.property
    rw [← h]
    exact orient_sign v x⟩
  exact Finite.of_injective F fun _ _ h => Subtype.ext (funext fun v =>
    congrArg Subtype.val (congrFun h v))

theorem bounded_chart (c : ℝ) : ∃ L : Set (Space w), IsCompact L ∧
    ∀ s, ‖toEuclidean s‖ ^ 2 ≤ c → s ∈ L := by
  let e := toEuclidean (E := Space w)
  refine ⟨e.symm '' Metric.closedBall 0 (Real.sqrt c),
    (isCompact_closedBall _ _).image e.symm.continuous,?_⟩
  intro s hs
  exact ⟨e s,by rw [Metric.mem_closedBall,dist_zero_right]; exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hs)).mpr hs,
    e.symm_apply_apply _⟩

theorem radial_compact (b : Gf K ⧸ U.val) (c : ℝ) :
    ∃ L : Set (X U), IsCompact L ∧ ∀ x, finitePart U x = b → radial w U x ≤ c → x ∈ L := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨L,hL,m⟩ := bounded_chart w c
  let F (e : Tag K) (s : Space w) := Adelic.mk U (y,sectionAt w e s)
  let := tags_finite (K := K)
  refine ⟨⋃ e, F e '' L, isCompact_iUnion fun e => hL.image ?_,?_⟩
  · exact continuous_quot_mk.comp (continuous_const.prodMk (section_cont w e))
  intro x a d
  induction x using Quot.inductionOn with
  | h x =>
    apply Set.mem_iUnion.mpr
    refine ⟨tag x.2,position w x.2,m _ d,?_⟩
    symm
    apply (mk_eq_iff U _ _).mpr
    exact ⟨QuotientGroup.eq.mp a,section_rep w x.2⟩

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.radial_compact
