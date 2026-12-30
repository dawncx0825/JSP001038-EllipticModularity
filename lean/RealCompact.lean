import RealVector

/-! Right orthogonal translations preserve each pair of opposite frequencies. -/
noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix Tangent
set_option maxHeartbeats 5400000

variable (k : R) (hk : k ∈ unitaryGroup (Fin 2) ℝ)
include hk

theorem orthogonal : k * kᵀ = 1 ∧ kᵀ * k = 1 := by
  simpa [star_eq_conjTranspose] using
    And.intro (mem_unitaryGroup_iff.mp hk) (mem_unitaryGroup_iff'.mp hk)

theorem det : k.det = 1 ∨ k.det = -1 := by
  have e := congrArg Matrix.det (orthogonal k hk).1
  rw [det_mul,det_transpose,det_one] at e
  exact sq_eq_one_iff.mp (by rw [pow_two,e])

theorem entries : k 0 0 = k.det * k 1 1 ∧ k 0 1 = -(k.det * k 1 0) := by
  have e : adjugate k = k.det • kᵀ := by
    calc
      adjugate k = adjugate k * (k * kᵀ) := by rw [(orthogonal k hk).1,mul_one]
      _ = _ := by rw [← mul_assoc,adjugate_mul,smul_mul_assoc,one_mul]
  have x := congrArg (fun m : R => m 1 1) e
  have y := congrArg (fun m : R => m 0 1) e
  simp [adjugate_fin_two] at x y
  exact ⟨x,neg_eq_iff_eq_neg.mp y⟩

theorem shift (i : Bool) (x : R) :
    z i (x*k) = z i k * z (if k.det = 1 then i else !i) x := by
  have a := entries k hk
  simp only [z,Matrix.mul_apply,Fin.sum_univ_two,a.1,a.2,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_neg]
  rcases det k hk with h | h <;> cases i <;>
    norm_num [h,signI] <;> ring_nf <;> simp [Complex.I_sq]

theorem right (e : ℕ) (i : Bool) (n : ℕ) (x : R) :
    term e i n (x*k) = (delta e k.det * (z i k ^ 2)^(n+1)) *
      term e (if k.det = 1 then i else !i) n x := by
  have r : radius (x*k) = radius x := by
    rw [radius,radius,transpose_mul,← mul_assoc,mul_assoc x k,(orthogonal k hk).1,mul_one]
  rw [term,term,det_mul,delta_mul,shift k hk,r,mul_pow,div_pow,mul_pow,div_pow]
  ring

omit hk in
theorem finite (e : ℕ) (i : Bool) (n : ℕ) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {f' | ∃ k : GL (Fin 2) ℝ, k.val ∈ unitaryGroup _ ℝ ∧
        f' = fun g => wave e i n (g * k)}) := by
  let p := fun j => wave e j n
  let V := Submodule.span ℂ (Set.range p)
  let : FiniteDimensional ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range p)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  have eq : (fun g => wave e i n (g*u)) =
      (delta e u.val.det * (z i u.val ^ 2)^(n+1)) • p (if u.val.det = 1 then i else !i) :=
    funext fun g => right u.val hu e i n g.val
  rw [eq]
  exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.finite
