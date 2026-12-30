import ArchChart

/-! Match the product chart with gln's adelic archimedean inclusion. -/
noncomputable section
namespace JSP1038.Realization.Model
open NumberField Matrix AutomorphicRepresentation
set_option maxHeartbeats 4500000
variable {K : Type} [Field K] [NumberField K]

def mixedGL (x : Gi K) : GL (Fin 2) (InfiniteAdeleSpace K) :=
  GeneralLinearGroup.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom
    (archProj (toSlice x).val)

theorem j_mixed (x : Gi K) : jArch (mixedGL x) = (toSlice x).val := by
  apply ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
    let M := (archProj (toSlice x).val).val
    change ((1 : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad K)) i j).1 +
      e.symm (((mixedGL x).val - 1) i j) = M i j
    have a : ((1 : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad K)) i j).1 =
        (1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) i j := by
      simp only [Matrix.one_apply]
      split <;> rfl
    rw [a,Matrix.sub_apply,map_sub]
    have b : e.symm ((mixedGL x).val i j) = M i j := e.symm_apply_apply _
    rw [b,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  · rw [(toSlice x).property]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change ((1 : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad K)) i j).2 + 0 =
      (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRingOf K)) i j
    rw [add_zero]
    simp only [Matrix.one_apply]
    split <;> rfl

end JSP1038.Realization.Model
#print axioms JSP1038.Realization.Model.j_mixed
