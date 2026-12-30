import DescentInduction

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} [Group Γ] {p n : ℕ}

open JSP1038LocalDeRham.KernelRepresentationShift
variable {R : AcyclicResolution₂ ℂ Γ} (S : Windows R)

theorem separate {v : R.X n} (e : (fun _ : Tuples Γ 1 => v) ∈ S.vanish n 1) :
    v = 0 := by
  have a := S.restrict e
  rw [S.empty,Submodule.mem_bot] at a
  exact (S.constant n v).symm.trans (congrFun a Fin.elim0)

theorem unroll (v : R.X (n+1))
    (e : Controls S (n+1) 1 (fun _ => v)) :
    ∃ u : R.X n, (∀ g, (R.X n).ρ g u = u) ∧ (R.d n).hom u = v := by
  obtain ⟨P,hP,k,a⟩ := e
  let H := shrink (S.avg n) P
  let u := H Fin.elim0
  refine ⟨u,fun g => ?_,?_⟩
  · have b := hP.shrink (S.avg n) (S.equiv n) g Fin.elim0
    exact b.symm.trans (congrArg H (Subsingleton.elim _ _))
  · have b : P - boundary H ∈ S.vanish n 1 := by
      rw [show P - boundary H = _ from homotopy (S.avg n) (S.constant n) P]
      exact S.restrict k
    have c (t : Tuples Γ 1) : boundary H t = u := by
      unfold boundary
      rw [Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul]
      exact congrArg H (Subsingleton.elim _ _)
    have d := (S.vanish _ _).add_mem a (S.vertical b)
    suffices v - deriv R n u = 0 from (sub_eq_zero.mp this).symm
    apply separate S
    convert d using 1
    funext t
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,map_sub,c]
    abel

theorem detect (a : FiniteTests S)
    {I : Type} [AddCommGroup I] [Module ℂ I] (u : I →ₗ[ℂ] (R.X n : Type))
    (h : ∀ x, R.IsClosedInvariant₂ n (u x)) :
    ∃ (J : Type) (_ : Finite J) (q : I →ₗ[ℂ] (J → ℂ)),
      ∀ x, q x = 0 → R.cl n (u x) = 0 := by
  let F : I →ₗ[ℂ] Column R n 1 := LinearMap.pi fun _ => u
  have cov (x : I) : Covariant (R.X n).ρ (F x) := fun g _ => ((h x).1 g).symm
  have eq (x : I) : boundary (F x) = 0 := by
    funext t
    change (∑ i : Fin 2, (-1 : ℂ)^i.val • u x) = 0
    simp [Fin.sum_univ_two]
  obtain ⟨J,hJ,q,hq⟩ := descent S a n 0 F cov eq (fun x _ => (h x).2)
  refine ⟨J,hJ,q,?_⟩
  intro x hx
  cases n with
  | zero =>
    have z : u x = 0 := separate S (hq x hx)
    have e := cl_lin 0 R _ _ (1 : ℂ) (h x) (h x)
    rw [one_smul,z,zero_add,one_smul] at e
    rw [z]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | succ n => exact (cl_ker n R _ (h x)).mpr (unroll S _ (hq x hx))

end JSP1038.Descent
#print axioms JSP1038.Descent.unroll
#print axioms JSP1038.Descent.detect
