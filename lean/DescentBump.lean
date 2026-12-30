import TriangularCutoff

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

def smoothOnSlices (U : Level K) (f : X U → ℝ) :=
  ∀ (y : Gf K) (e : Tag K), ContDiff ℝ ∞
    (fun s => f (Adelic.mk U (y,sectionAt w e s)))

def edge (w : InfinitePlace K) (U : Level K) (x : X U) : Tag K :=
  Quot.lift (fun z : G K => tag z.2) (by
    rintro z _ ⟨b,_,h,rfl⟩
    exact (same_pos w z.2 b.2 h).1.symm) x

theorem section_eq (y : Gf K) (x : Gi K) :
    Adelic.mk U (y,sectionAt w (tag x) (position w x)) = Adelic.mk U (y,x) := by
  symm
  apply (mk_eq_iff U _ _).mpr
  exact ⟨by change y⁻¹ * y ∈ U.val; simp,section_rep w x⟩

theorem slice_bump (O : Set (X U)) (ho : IsOpen O) :
    ∃ f : X U → ℝ, smoothOnSlices w U f ∧ Function.support f = O ∧ ∀ x, 0 ≤ f x := by
  let F (b : Gf K ⧸ U.val) (e : Tag K) (s : Space w) :=
    Adelic.mk U (b.out,sectionAt w e s)
  have c (b e) : Continuous (F b e) :=
    continuous_quot_mk.comp (continuous_const.prodMk (section_cont w e))
  choose a ha h k using fun b e =>
    (ho.preimage (c b e)).exists_contDiff_support_eq (n := ⊤)
  let f (x : X U) := a (finitePart U x) (edge w U x) (posX w U x)
  refine ⟨f,?_,?_,fun x => (k _ _ (Set.mem_range_self _)).1⟩
  · intro y e
    convert h (y : Gf K ⧸ U.val) e using 1
    symm
    funext s
    change a _ _ s = a (y : Gf K ⧸ U.val) (tag (sectionAt w e s))
      (position w (sectionAt w e s))
    rw [tag_section,pos_section]
  · ext x
    induction x using Quot.inductionOn with
    | h x =>
      let b : Gf K ⧸ U.val := x.1
      change position w x.2 ∈ Function.support (a b (tag x.2)) ↔ Adelic.mk U x ∈ O
      rw [ha,Set.mem_preimage]
      have d : b.out⁻¹ * x.1 ∈ U.val := QuotientGroup.eq.mp (Quotient.out_eq b)
      dsimp only [F]
      rw [SliceChart.same_base _ _ d,section_eq]

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.slice_bump
