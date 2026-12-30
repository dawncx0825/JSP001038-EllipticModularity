import DecayGrowth
import DecaySlice
import DecayCover

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]


open Decay
open scoped ComplexConjugate
variable {U : Level K} {S : EndData U} {y : Gf K}

def moderate {A : Type} (S : EndData U) (y : Gf K) (f : A → Gi K → ℂ) :=
  ∀ {I : Type} (T : Scale I) (x : I → Gi K) (a : I → A),
    (∀ i, inside S y (x i) (T.t i)) → T.grows fun i => f (a i) (x i)

theorem rapid_mul {A : Type} {f : Gi K → ℂ} {g : A → Gi K → ℂ}
    (p : rapidOn (enlarged S.C) f) (h : moderate S y g) :
    ∃ C : ℝ, ∀ a x t, inside S y x t → ‖conj (f x) * g a x‖ ≤ C := by
  let I := A × {z : Gi K × ℝ // inside S y z.1 z.2}
  let T : Scale I := ⟨fun i => i.2.val.2, fun i => i.2.property.2.1⟩
  obtain ⟨m,B,b,k⟩ := h T (fun i => i.2.val.1) (fun i => i.1) (fun i => i.2.property)
  obtain ⟨R,_,r⟩ := p m
  refine ⟨B*R,fun a x t d => ?_⟩
  have l : ‖g a x‖ ≤ B*t^m := k (a,⟨(x,t),d⟩)
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans
    ((show ‖f x‖ * (B*t^m) = B*(‖f x‖*t^m) by ring).le.trans
      (mul_le_mul_of_nonneg_left (r x t d.2.1 d.2.2.1 d.2.2.2) b.le))

end JSP1038.Siegel
#print axioms JSP1038.Siegel.rapid_mul
