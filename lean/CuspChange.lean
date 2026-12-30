import CuspSmooth
import TriangularGluing

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)

variable (S : EndData U) (n : ℕ)

theorem panel_eq (x : G K) :
    Adelic.mk U (panel w x.1 (tag x.2) (position w x.2)) = Adelic.mk U x := by
  obtain ⟨b,h,t⟩ := same_rep w x.2
  symm
  exact Quot.sound (r := rel U) ⟨(1,b),U.val.one_mem,h,Prod.ext (mul_one _).symm t.symm⟩

theorem clipAt_pos (x : G K) :
    clipAt w S n x.1 (tag x.2) (position w x.2) = clip w S n (Adelic.mk U x) := by
  rw [clipAt,panel_eq]

theorem clipAt_right {y z : Gf K} (h : y⁻¹ * z ∈ U.val) (e : Tag K) :
    clipAt w S n y e = clipAt w S n z e := by
  funext s
  apply congrArg (clip w S n)
  exact Quot.sound (r := rel U) ⟨(y⁻¹*z,1),h,compact_one,
    Prod.ext (mul_inv_cancel_left _ _).symm (mul_one _).symm⟩

theorem clipAt_left (g : RationalGroup K) (y : Gf K) (e : Tag K) (s : Space w) :
    clipAt w S n ((JSP1038.diagonal g⁻¹).1*y) (perm g e) (((coords w).change g).f s) =
    ((coords w).change g).f (clipAt w S n y e s) := by
  let a := JSP1038.diagonal g⁻¹ * panel w y e s
  have p : tag a.2 = perm g e := by
    simp only [a,Prod.snd_mul,panel,perm_eval,tag_section]
  have q : position w a.2 = ((coords w).change g).f s := by
    change position w ((JSP1038.diagonal g⁻¹).2 * sectionAt w e s) =
      Triangle.act w (JSP1038.diagonal g⁻¹).2 s
    rw [← act_eval,pos_section]
  rw [← p,← q,show (JSP1038.diagonal g⁻¹).1*y = a.1 from rfl,clipAt_pos]
  exact clip_action w S n g⁻¹ (Adelic.mk U (panel w y e s))

def clipChange (y : Gf K) (e : Tag K) : Domain.Change (domain w) where
  f := clipAt w S n y e
  maps := fun _ _ => Set.mem_univ _
  sm := fun _ _ => (clipAt_smooth w S n y e).contDiffAt

theorem pull_identity (y : Gf K) (e : Tag K) {k : ℕ} (a : (domain w).forms k)
    (s : Space w) : ∀ᶠ j : ℕ in atTop, ((clipChange w S j y e).pull k a).val s = a.val s := by
  filter_upwards [clipAt_id w S y e s] with j hj
  have h : (clipChange w S j y e).f =ᶠ[𝓝 s] id := hj
  rw [Domain.Change.pull_eval _ _ (show s ∈ (domain w).U from Set.mem_univ _),
    Domain.Change.trans,h.fderiv_eq,h.eq_of_nhds,fderiv_id]
  exact ContinuousAlternatingMap.ext fun _ => rfl

end JSP1038.Siegel
#print axioms JSP1038.Siegel.panel_eq
#print axioms JSP1038.Siegel.clipAt_right
#print axioms JSP1038.Siegel.clipAt_left
#print axioms JSP1038.Siegel.pull_identity
