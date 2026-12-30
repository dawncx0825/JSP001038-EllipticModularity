import Mathlib

noncomputable section
namespace JSP1038.Descent
open scoped Classical
set_option maxHeartbeats 1200000
variable {Γ : Type} {p n : ℕ}

abbrev Tuples (Γ : Type) (p : ℕ) := Fin p → Γ
abbrev Rows (Γ : Type) (p : ℕ) (V : Type) := Tuples Γ p → V

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def boundary (F : Rows Γ p V) : Rows Γ (p+1) V :=
  fun t => ∑ i : Fin (p+1), (-1 : ℂ) ^ i.val • F (t ∘ i.succAbove)

theorem boundary_map (u : V →ₗ[ℂ] W) (F : Rows Γ p V) :
    boundary (u ∘ F) = u ∘ boundary F := by
  funext t
  simp only [boundary,Function.comp_apply,map_sum,map_smul]

theorem boundary_sub (F H : Rows Γ p V) :
    boundary (F - H) = boundary F - boundary H := by
  funext t
  simp only [boundary,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

def insertFirst (a : Γ) (F : Rows Γ (p+1) V) : Rows Γ p V :=
  fun t => F (Fin.cons a t)

theorem boundary_cons (a : Γ) (F : Rows Γ (p+1) V) (t : Tuples Γ (p+1)) :
    boundary F (Fin.cons a t) = F t - boundary (insertFirst a F) t := by
  have e (i : Fin (p+1)) : (Fin.cons a t : Tuples Γ (p+2)) ∘ i.succ.succAbove =
      Fin.cons a (t ∘ i.succAbove) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.succ_succAbove_succ]
  rw [boundary,Fin.sum_univ_succ,boundary]
  have q : (Fin.cons a t : Tuples Γ (p+2)) ∘ Fin.succ = t := by ext; simp
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.succAbove_zero,q,e,Fin.val_succ,
    pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,insertFirst]

theorem square (F : Rows Γ p V) : boundary (boundary F) = 0 := by
  induction p with
  | zero =>
    have h (t : Tuples Γ 1) : boundary F t = F Fin.elim0 := by
      rw [boundary,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.val_zero,pow_zero,one_smul]
      exact congrArg F (Subsingleton.elim _ _)
    funext t
    change (∑ i : Fin 2, (-1 : ℂ)^i.val • boundary F (t ∘ i.succAbove)) = 0
    simp [h,Fin.sum_univ_two]
  | succ p ih =>
    funext t
    rw [← Fin.cons_self_tail t,boundary_cons]
    have h : insertFirst (t 0) (boundary F) = F - boundary (insertFirst (t 0) F) :=
      funext fun u => boundary_cons _ _ u
    rw [h,boundary_sub,ih,sub_zero,sub_self]
    rfl

end JSP1038.Descent
#print axioms JSP1038.Descent.boundary_cons
#print axioms JSP1038.Descent.square
