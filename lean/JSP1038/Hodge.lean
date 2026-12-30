import JSP1038.Cartan

/-! Signed complement on the exterior basis. On each degree this differs
from the usual oriented Hodge star by a constant sign. As in gln's
JSP1038LocalDeRham/ConjugateStar.lean, contraction becomes exterior
multiplication. We calculate the sign directly and conjugate only after descent. -/
noncomputable section
namespace JSP1038.Cartan
open Exterior Matrix
variable {I J M : Type} [Fintype I] [LinearOrder I] [Fintype J]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
set_option maxHeartbeats 1150000

def parity (T : Finset I) : ℂ :=
  ∏ i ∈ T, (-1 : ℂ)^((Finset.univ : Finset I).filter (· < i)).card

def complement : Module.End ℂ (F I M) where
  toFun x S := parity Sᶜ • x Sᶜ
  map_add' _ _ := by funext; simp [smul_add]
  map_smul' _ _ := by funext; exact smul_comm _ _ _

theorem sign (i : I) (S : Finset I) (hi : i ∈ S) :
    (-1 : ℂ)^(S.filter (· < i)).card * parity (insert i Sᶜ) =
      parity Sᶜ * (-1 : ℂ)^(Sᶜ.filter (· < i)).card := by
  have hd : Disjoint (S.filter (· < i)) (Sᶜ.filter (· < i)) := by
    simp only [Finset.disjoint_left,Finset.mem_filter,Finset.mem_compl]
    exact fun _ ha hb => hb.1 ha.1
  have he : (S.filter (· < i)) ∪ (Sᶜ.filter (· < i)) =
      (Finset.univ : Finset I).filter (· < i) := by
    ext a
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,Finset.mem_compl]
    tauto
  have hc := Finset.card_union_of_disjoint hd
  rw [he] at hc
  unfold parity
  rw [Finset.prod_insert (by simpa using hi),hc,pow_add,← mul_assoc,← mul_assoc,← mul_pow]
  simp [mul_comm]

theorem wedge (i : I) (x : F I M) (S : Finset I) :
    mat (eps ℂ i) x S =
      if i ∈ S then ((-1 : ℂ)^(S.filter (· < i)).card) • x (S.erase i) else 0 := by
  rw [mat_apply]
  by_cases h : i ∈ S
  · rw [ite_eq_left h, Finset.sum_eq_single (S.erase i)]
    · rw [eps_apply,ite_eq_left ⟨Finset.notMem_erase i S,(Finset.insert_erase h).symm⟩,
        filter_lt_erase_self]
    · intro T _ hT
      rw [eps_apply,ite_eq_right,zero_smul]
      rintro ⟨h1,rfl⟩
      exact hT (Finset.erase_insert h1).symm
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro T _
    rw [eps_apply,ite_eq_right,zero_smul]
    rintro ⟨_,rfl⟩
    exact h (Finset.mem_insert_self _ _)

theorem contraction (i : I) (x : F I M) (S : Finset I) :
    mat (eps ℂ i)ᵀ x S =
      if i ∉ S then ((-1 : ℂ)^(S.filter (· < i)).card) • x (insert i S) else 0 := by
  rw [mat_apply]
  classical
  by_cases h : i ∈ S
  · simp [eps_apply,h]
  · rw [ite_eq_left h, Finset.sum_eq_single (insert i S)]
    · simp [eps_apply,h]
    · intro T _ hT
      simp [eps_apply,hT]
    · simp

theorem swap_star (i : I) (x : F I M) :
    mat (eps ℂ i) (complement x) = complement (mat (eps ℂ i)ᵀ x) := by
  funext S
  change mat (eps ℂ i) (complement x) S = parity Sᶜ • mat (eps ℂ i)ᵀ x Sᶜ
  rw [wedge,contraction]
  by_cases h : i ∈ S
  · rw [ite_eq_left h,ite_eq_left (by simpa using h)]
    change _ • (parity (S.erase i)ᶜ • x (S.erase i)ᶜ) = _
    rw [Finset.compl_erase,smul_smul,smul_smul,sign i S h]
  · simp [h]

theorem comm_star (D : Module.End ℂ M) (x : F I M) :
    op D (complement x) = complement (op D x) := by
  funext S
  exact map_smul D (parity Sᶜ) (x Sᶜ)

theorem Frame.star_closed (B : Frame I J M) {x : F I M} (h : B.q x = 0) :
    B.d (complement x) = 0 := by
  unfold Frame.d
  simp only [comm_star,swap_star,← map_sum]
  exact (congrArg complement h).trans (map_zero _)
end JSP1038.Cartan
