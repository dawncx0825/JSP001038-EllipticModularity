import JSP1038.ArchPath
import JSP1038.SimplexCone
import JSP1038.Proper

/-! Explicit componentwise contraction of the actual right quotient and
the corresponding cones on singular simplices, in arbitrary signature. -/
noncomputable section
namespace JSP1038.Adelic
open CategoryTheory NumberField Topology SimplexCone
open scoped unitInterval
set_option maxHeartbeats 1800000
variable {K : Type} [Field K]
namespace Gram

abbrev Signs := ({1,-1} : Set ℂ)
def sign (v : InfinitePlace K) (g : Gi K) : Signs := ⟨orient v g,orient_sign v g⟩

variable [NumberField K]

def orientation (U : Level K) (v : InfinitePlace K) : X U → Signs :=
  Quot.lift (fun x => sign v x.2) (by
    rintro x _ ⟨b,_,⟨r,hr,h⟩,rfl⟩
    exact Subtype.ext (orient_mul v x.2 b.2 hr (h v).1 (h v).2).symm)

theorem orientation_cont (U : Level K) (v : InfinitePlace K) :
    Continuous (orientation U v) :=
  continuous_quot_lift _ ((orient_cont v).comp continuous_snd |>.subtype_mk _)

theorem finite_cont (U : Level K) : Continuous (finitePart U) :=
  continuous_quot_lift _ ((QuotientGroup.isQuotientMap_mk U.val).continuous.comp continuous_fst)

variable (U : Level K) (w : InfinitePlace K)

def project : C(I × G K,I × X U) :=
  ⟨Prod.map id (mk U),continuous_id.prodMap (mk_open U).continuous⟩

theorem project_quot : IsQuotientMap (project U) :=
  (IsOpenQuotientMap.id.prodMap (mk_open U)).isQuotientMap

def deform : C(I × G K,X U) :=
  ⟨fun p => mk U (p.2.1,path w (p.1,p.2.2)), (mk_open U).continuous.comp
    (continuous_snd.fst.prodMk ((path_cont w).comp (continuous_fst.prodMk continuous_snd.snd)))⟩

theorem respects : Function.FactorsThrough (deform U w) (project U) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ (h : (t,mk U x) = (u,mk U y))
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  have b := (mk_eq_iff U x y).mp he
  have k : path w (t,y.2) = path w (t,x.2) := by
    simpa using path_invariant w t x.2 (x.2⁻¹*y.2) b.2
  change mk U (x.1,path w (t,x.2)) = mk U (y.1,path w (t,y.2))
  rw [k,mk_eq_iff]
  refine ⟨b.1,?_⟩
  simp only [Prod.snd_mul,Prod.snd_inv,inv_mul_cancel]
  exact (rightGroup U).one_mem.2

def homotopy := (project_quot U).lift (deform U w) (respects U w)

theorem homotopy_mk (t : I) (x : G K) :
    homotopy U w (t,mk U x) = mk U (x.1,path w (t,x.2)) :=
  DFunLike.congr_fun ((project_quot U).lift_comp (deform U w) (respects U w)) (t,x)

theorem one (x : X U) : homotopy U w (1,x) = x := by
  induction x using Quot.inductionOn with
  | h x =>
    rw [show Quot.mk (rel U) x = mk U x from rfl,homotopy_mk,eq_comm,mk_eq_iff]
    exact ⟨by simp,endpoint w x.2⟩

theorem zero_eq (x y : X U) (f : finitePart U x = finitePart U y)
    (s : ∀ v, orientation U v x = orientation U v y) :
    homotopy U w (0,x) = homotopy U w (0,y) := by
  induction x using Quot.inductionOn with
  | h x =>
    induction y using Quot.inductionOn with
    | h y =>
      have k : path w (0,x.2) = path w (0,y.2) := by
        funext v
        apply Units.ext
        apply Matrix.ext
        intro i j
        apply (InfinitePlace.Completion.extensionEmbedding v).injective
        have e : orient v x.2 = orient v y.2 := congrArg Subtype.val (s v)
        have q : evalArch v (path w (0,x.2)) = evalArch v (path w (0,y.2)) := by
          rw [path_eval,path_eval,at_zero,at_zero,e]
        exact congrArg (fun M : Tangent.Mat => M i j) q
      change homotopy U w (0,mk U x) = homotopy U w (0,mk U y)
      rw [homotopy_mk,homotopy_mk,k,mk_eq_iff]
      refine ⟨QuotientGroup.eq.mp f,?_⟩
      simp only [Prod.snd_mul,Prod.snd_inv,inv_mul_cancel]
      exact (rightGroup U).one_mem.2

def retract : SimplexCone.Retraction (X U) where
  H := homotopy U w
  one := one U w
  zero n s x y := by
    let : DiscreteTopology (Gf K ⧸ U.val) := QuotientGroup.discreteTopology U.property.1
    let : Finite Signs := (Set.finite_singleton (-1 : ℂ)).insert 1 |>.to_subtype
    apply zero_eq
    · exact isPreconnected_univ.constant ((finite_cont U).comp s.continuous).continuousOn
        (Set.mem_univ x) (Set.mem_univ y)
    · intro v
      exact isPreconnected_univ.constant ((orientation_cont U v).comp s.continuous).continuousOn
        (Set.mem_univ x) (Set.mem_univ y)

end Gram

variable [NumberField K]

def cones (U : Level K) : Cones (TopCat.of (X U)) :=
  (Gram.retract U (Classical.arbitrary _)).cones

def actualTower (U : Level K) : FreeTower K :=
  (domain U (fun L _ => cones L)).base.geometry.tower

open scoped TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V]
local instance : AddCommGroup ((Tangent.arch K).W ⊗[ℂ] V) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem of_paper (U : Level K) (π : Representation ℂ (Gf K) V)
    (s : ∀ x, ∃ L, x ∈ invariants π L)
    (P : PaperData (actualTower U) ((Tangent.arch K).action π) (bottomDegree K)) :
    Embeds (Copies π) (targetAction K (bottomDegree K)) ∧ Embeds π (totalAction K) :=
  of_cones π s (fun L _ => cones L) P

end JSP1038.Adelic
