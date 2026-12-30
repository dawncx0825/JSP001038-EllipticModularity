import DescentOpen

noncomputable section
namespace JSP1038.Flat.Triangle
open Descent Adelic Adelic.Sections Adelic.Sections.ArchComplex NumberField Filter Topology
open scoped Classical ContDiff
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
variable {U : Level K} {W : Cutoff U} {n p : ℕ}

abbrev SForm (U : Level K) (n : ℕ) := (sectionRep U ((archComplex w).X n) : Type)
variable (r : RegularCut w W)

def vanished (n p : ℕ) : Submodule ℂ (Rows (RationalGroup K) p (SForm w U n)) where
  carrier := {F | ∀ t x, active W t x → (chart w W r n).ev (F t) x = 0}
  zero_mem' := by intro t x _; simp
  add_mem' := by
    intro F H h k t x a
    simp only [Pi.add_apply,map_add,h t x a,k t x a,add_zero]
  smul_mem' := by
    intro c F h t x a
    simp only [Pi.smul_apply,map_smul,h t x a,smul_zero]

theorem vanished_empty (n : ℕ) : vanished w r n 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro F h
  rw [Submodule.mem_bot]
  funext t
  apply (chart w W r n).inj
  rw [Pi.zero_apply,map_zero]
  exact funext fun x => h t x (fun i => Fin.elim0 i)

theorem vanished_shrink {F : Rows (RationalGroup K) (p+1) (SForm w U n)}
    (h : F ∈ vanished w r n (p+1)) :
    shrink (chart w W r n).average.sum F ∈ vanished w r n p := by
  intro t x hx
  let C := chart w W r n
  change C.ev (C.sum (fun g => F (Fin.cons g t))) x = 0
  rw [C.eval_sum,SliceChart.weighted]
  apply finsum_eq_zero_of_forall_eq_zero
  intro g
  by_cases a : W.w (g⁻¹ • Adelic.mk U x) = 0
  · rw [a,zero_smul]
  · exact (congrArg (W.w (g⁻¹ • Adelic.mk U x) • ·)
      (h (Fin.cons g t) x (active_cons hx a))).trans (smul_zero _)

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.vanished_empty
#print axioms JSP1038.Flat.Triangle.vanished_shrink
