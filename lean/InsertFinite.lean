import JSP1038.FiniteTensor
import Mathlib.RepresentationTheory.Irreducible

noncomputable section
namespace JSP1038.FiniteTensor
open Flath Multi Function Filter PiTensorProduct Topology NumberField IsDedekindDomain Congruence
open scoped Classical TensorProduct
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] [NumberField K]

abbrev LocalMat (v : Place K) := Matrix (Fin 2) (Fin 2) (v.adicCompletion K)
abbrev FinMat (K : Type) [Field K] [NumberField K] :=
  Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)

def insertMatrix (v : Place K) (A : LocalMat v) : FinMat K :=
  fun i j => ⟨fun w => (update (fun z : Place K => (1 : LocalMat z)) v A w) i j,by
    filter_upwards [eventually_cofinite_ne v] with w hw
    rw [update_of_ne hw]
    rw [Matrix.one_apply]
    split <;> simp⟩

theorem component_insert (v : Place K) (A : LocalMat v) (w : Place K) :
    (component w).mapMatrix (insertMatrix v A) =
      update (fun z : Place K => (1 : LocalMat z)) v A w := rfl

theorem insert_mul (v : Place K) (A B : LocalMat v) (h : A * B = 1) :
    insertMatrix v A * insertMatrix v B = 1 := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext w
  change ((component w).mapMatrix (insertMatrix v A * insertMatrix v B)) i j =
    ((component w).mapMatrix (1 : FinMat K)) i j
  rw [map_mul,map_one,component_insert,component_insert]
  by_cases hw : w = v
  · subst w; rw [update_self,update_self,h]
  · rw [update_of_ne hw,update_of_ne hw,one_mul]

def insertAt (v : Place K) (g : GroupAt v) : Gf K :=
  ⟨insertMatrix v g.val,insertMatrix v (g⁻¹).val,
    insert_mul _ _ _ (Units.mul_inv g),insert_mul _ _ _ (Units.inv_mul g)⟩

theorem insert_self (v : Place K) (g : GroupAt v) : atPlace v (insertAt v g) = g := by
  apply Units.ext
  change (component v).mapMatrix (insertMatrix v g.val) = g.val
  rw [component_insert,update_self]

theorem insert_other {v w : Place K} (g : GroupAt v) (h : w ≠ v) :
    atPlace w (insertAt v g) = 1 := by
  apply Units.ext
  change (component w).mapMatrix (insertMatrix v g.val) = 1
  rw [component_insert,update_of_ne h]

namespace Factors
variable {Y : Place K → Type} [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)]
variable (F : Factors Y)

theorem insert_full (v : Place K) (g : GroupAt v) :
    F.full (insertAt v g) = atOne v (F.localRep v g) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change F.full _ (tprod ℂ y) = atOne _ _ (tprod ℂ y)
  rw [F.pure_action,atOne_tprod]
  apply congrArg
  funext w
  by_cases hw : w = v
  · subst w; rw [insert_self,update_self]
  · rw [insert_other _ hw,update_of_ne hw,map_one]; rfl

end Factors
end JSP1038.FiniteTensor
#print axioms JSP1038.FiniteTensor.Factors.insert_full
