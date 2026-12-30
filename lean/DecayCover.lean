import DecayRotation

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)


def Stable (U : Level K) (f : G K → ℂ) :=
  (∀ γ x, f (JSP1038.diagonal γ * x) = f x) ∧
  (∀ y z : Gf K, y⁻¹*z ∈ U.val → ∀ x, f (y,x) = f (z,x)) ∧
  (∀ y x z, scalarAt z → f (y,x*z) = f (y,x))

variable {f : G K → ℂ}

theorem Stable.continuous (h : Stable U f)
    (a : ∀ y, Continuous (fun x => f (y,x))) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  have d : ContinuousAt (fun t : G K => z.1⁻¹ * t.1) z :=
    (continuous_const.mul continuous_fst).continuousAt
  have t : ∀ᶠ u : G K in 𝓝 z, z.1⁻¹ * u.1 ∈ U.val :=
    d (U.property.1.mem_nhds (by simp))
  apply ((a z.1).comp (continuous_snd (X := Gf K))).continuousAt.congr
  filter_upwards [t] with u hu
  exact h.2.1 _ _ hu u.2

def inside (S : EndData U) (y : Gf K) (x : Gi K) (t : ℝ) :=
  Adelic.mk U (y,x) ∈ stripSet S ∧ 1 ≤ t ∧ shape (enlarged S.C) x ∧
    balanced (enlarged S.C) t x

theorem representatives (S : EndData U) :
    ∃ A : Finset (Gf K), ∀ x : G K, ∃ y ∈ A, ∃ u t, inside S y u t ∧
      ∀ l : G K → ℂ, Stable U l → l x = l (y,u) := by
  let : DiscreteTopology (Gf K ⧸ U.val) := QuotientGroup.discreteTopology U.property.1
  have p := (S.compact.image (QuotientGroup.continuous_mk (N := U.val))).finite_of_discrete
  refine ⟨p.toFinset.image Quotient.out,fun x => ?_⟩
  obtain ⟨g,z,hz,e⟩ := S.cover x
  rw [act_mk,mk_eq_iff] at e
  let a := JSP1038.diagonal g * x
  obtain ⟨b,c,k,d,j,q⟩ := remove_scalar (g := z.2⁻¹*a.2) e.2
  have m : a.2 = z.2*b*c := by rw [mul_assoc,← q,mul_inv_cancel_left]
  obtain ⟨l,s,t,i⟩ := S.bounds z hz
  let r : Gf K ⧸ U.val := z.1
  have o : r.out⁻¹ * z.1 ∈ U.val := QuotientGroup.eq.mp (Quotient.out_eq r)
  have u : Adelic.mk U (r.out,z.2*b) = Adelic.mk U z := by
    symm
    refine Quot.sound (r := rel U) ⟨(z.1⁻¹*r.out,b),?_,d,Prod.ext (mul_inv_cancel_left _ _).symm rfl⟩
    simpa using U.val.inv_mem o
  refine ⟨r.out,Finset.mem_image.mpr ⟨r,p.mem_toFinset.mpr ⟨z.1,l,rfl⟩,rfl⟩,z.2*b,max 1 t,
    ⟨by rw [u]; exact ⟨z,hz,rfl⟩,le_max_left _ _,rotate_bounds S.pos s i k⟩,?_⟩
  intro F h
  rw [← h.1 g]
  change F (a.1,a.2) = _
  rw [m,h.2.2 _ _ _ j,← h.2.1 z.1 a.1 e.1,← h.2.1 _ _ o]

theorem bound_global {I : Type} (S : EndData U) (F : I → G K → ℂ)
    (h : ∀ i, Stable U (F i))
    (k : ∀ y : Gf K, ∃ B : ℝ, ∀ i x t, inside S y x t → ‖F i (y,x)‖ ≤ B) :
    ∃ B : ℝ, ∀ i x, ‖F i x‖ ≤ B := by
  choose B b using k
  obtain ⟨A,a⟩ := representatives S
  obtain ⟨C,c⟩ := (A.finite_toSet.image B).bddAbove
  refine ⟨C,fun i x => ?_⟩
  obtain ⟨y,m,u,t,d,e⟩ := a x
  rw [e _ (h i)]
  exact (b y i u t d).trans (c ⟨y,m,rfl⟩)

end JSP1038.Siegel
#print axioms JSP1038.Siegel.Stable.continuous
#print axioms JSP1038.Siegel.representatives
#print axioms JSP1038.Siegel.bound_global
