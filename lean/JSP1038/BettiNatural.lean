import JSP1038.Betti
noncomputable section
namespace JSP1038
open CategoryTheory JSP1038LocalDeRham.KernelRepresentationShift
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K] {Γ : Type} [Group Γ]
variable {U L : Level K} {n : ℕ} {C : FreeCover Γ U} {D : FreeCover Γ L}
  {p : TopCat.of (Y L) ⟶ TopCat.of (Y U)}
namespace FreeCover
namespace Lift
variable (f : Lift C D p)

def linearC (n : ℕ) : (stageRepC Γ U n : Type) →ₗ[ℂ] (stageRepC Γ L n : Type) :=
  (D.coordsC n).symm.toLinearMap.comp
    ((LinearMap.funLeft ℂ ℂ (fun s : Simplex n ⟶ D.X => s ≫ f.top)).comp
      (C.coordsC n).toLinearMap)

theorem specC (n : ℕ) (v : stageRepC Γ U n) (s : Simplex n ⟶ D.X) :
    D.coordsC n (f.linearC n v) s = C.coordsC n v (s ≫ f.top) := by
  simp [linearC]

def pullC (n : ℕ) : stageRepC Γ U n ⟶ stageRepC Γ L n :=
  Rep.ofHom ⟨f.linearC n,fun g => by
    apply LinearMap.ext
    intro v
    apply (D.coordsC n).injective
    funext s
    simp only [LinearMap.comp_apply,f.specC,C.actionC,D.actionC,Category.assoc,f.equiv]⟩

theorem pull_specC (n : ℕ) (v : stageRepC Γ U n) (s : Simplex n ⟶ D.X) :
    D.coordsC n ((f.pullC n).hom v) s = C.coordsC n v (s ≫ f.top) := f.specC n v s

theorem commC (n : ℕ) (v : stageRepC Γ U n) :
    (f.pullC (n+1)).hom ((C.diffC n).hom v) = (D.diffC n).hom ((f.pullC n).hom v) := by
  apply (D.coordsC _).injective
  funext s
  simp only [f.pull_specC,C.d_specC,D.d_specC,deltaC,Category.assoc]

def morC : AcyclicResolution₂.Mor C.resolutionC D.resolutionC where
  f := f.pullC
  fM := kerLift (D.diffC 0) (kerIncl (C.diffC 0) ≫ f.pullC 0) (by
    intro m
    change kerRep (C.diffC 0) at m
    change (D.diffC 0).hom ((f.pullC 0).hom ((kerIncl (C.diffC 0)).hom m)) = 0
    rw [← f.commC,kerIncl_zero,map_zero])
  comm := f.commC
  comm_e _ := rfl

end Lift
end FreeCover

namespace Period
open FreeCover
variable (p : TopCat.of (Y L) ⟶ TopCat.of (Y U))
def back (x : closed U n) : closed L n := by
  refine ⟨fun s => x.val (s ≫ p),?_⟩
  apply LinearMap.mem_ker.mpr
  funext s
  have h := congrFun (show diff U n x.val = 0 from x.property) (s ≫ p)
  change deltaC (X := TopCat.of (Y L)) (fun t : Sing L n => x.val (t ≫ p)) s = 0
  change deltaC (X := TopCat.of (Y U)) x.val (s ≫ p) = 0 at h
  simpa only [deltaC,Category.assoc] using h

theorem restrict_back (x : closed U n) (z : H L n) :
    restrictC L n (back p x) z = restrictC U n x (pushH n p z) := by
  obtain ⟨t,rfl⟩ := (bd L n).mkQ_surjective z
  have e : evalC L n (back p x).val = (evalC U n x.val).comp (push n p) := by
    apply (evalC L n).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext s
    change x.val (s ≫ p) = evalC U n x.val (push n p (Finsupp.single s 1))
    rw [push,on_one]
    exact (congrFun ((evalC U n).symm_apply_apply x.val) (s ≫ p)).symm
  exact DFunLike.congr_fun e t.val

variable {p}
theorem group_back (f : C.Lift D p) (x : closed U n) :
    groupClass D n (back p x) =
      groupCohomology.map (.id Γ) f.morC.fM n (groupClass C n x) := by
  have e : (f.morC.f n).hom (C.upC n x.val) = D.upC n (back p x).val := by
    apply (D.coordsC _).injective
    funext s
    change D.coordsC _ ((f.pullC n).hom (C.upC n x.val)) s = _
    rw [f.pull_specC,C.upC_apply,D.upC_apply,Category.assoc,f.square]
    rfl
  have h := cl_nat n _ _ f.morC _ (goodC C x)
  rw [e] at h
  exact h

theorem natural_group (f : C.Lift D p) (x : groupCohomology C.resolutionC.M n) (z : H L n) :
    fromGroup D n (groupCohomology.map (.id Γ) f.morC.fM n x) z =
      fromGroup C n x (pushH n p z) := by
  obtain ⟨c,rfl⟩ := class_surj C n x
  rw [← group_back f,fromGroup_class,fromGroup_class,restrict_back]
end Period
end JSP1038
