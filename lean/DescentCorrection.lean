import DescentWindows

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

open JSP1038LocalDeRham.KernelRepresentationShift
variable {R : AcyclicResolution₂ ℂ Γ} (S : Windows R)

theorem deriv_equiv (R : AcyclicResolution₂ ℂ Γ) (n : ℕ) (g : Γ) (v : R.X n) :
    deriv R n ((R.X n).ρ g v) = (R.X (n+1)).ρ g (deriv R n v) :=
  Rep.hom_comm_apply _ g v

theorem correct {P : Column R n (p+1)} (h : Covariant (R.X n).ρ P)
    (k : Controls S n (p+2) (boundary P)) :
    Controls S (n+1) (p+1) (deriv R n ∘ P) := by
  cases n with
  | zero =>
    refine ⟨P,h,k,?_⟩
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨Q,hQ,eq,ep⟩ := k
    let H := shrink (S.avg n) Q
    have cov := hQ.shrink (S.avg n) (S.equiv n)
    refine ⟨P - deriv R n ∘ H,h.sub (cov.map _ (deriv_equiv R n)),?_,?_⟩
    · have b : Q - boundary H ∈ S.vanish n (p+2) := by
        rw [show Q - boundary H = _ from homotopy (S.avg n) (S.constant n) Q]
        exact S.restrict eq
      have a := (S.vanish _ _).add_mem ep (S.vertical b)
      rw [boundary_sub,boundary_map]
      convert a using 1
      funext t
      simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,map_sub]
      abel
    · have z : deriv R (n+1) ∘ P - deriv R (n+1) ∘ (P - deriv R n ∘ H) = 0 := by
        funext t
        simp only [Pi.sub_apply,Function.comp_apply,map_sub,Pi.zero_apply]
        rw [show deriv R (n+1) (deriv R n (H t)) = 0 from R.sq _ _,sub_zero,sub_self]
      rw [z]
      exact Submodule.zero_mem _

end JSP1038.Descent
#print axioms JSP1038.Descent.correct
