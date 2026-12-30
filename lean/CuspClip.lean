import CuspTrim

noncomputable section
namespace JSP1038.Siegel
open Adelic Matrix NumberField Tangent
open scoped ContDiff Classical ComplexConjugate Pointwise
set_option maxHeartbeats 1900000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram Flat Flat.Triangle
open Filter Topology
variable {U : Level K} (w : InfinitePlace K)

def motion (g : RationalGroup K) := Triangle.act w (JSP1038.diagonal g).2

theorem motion_one (s : Space w) : motion w 1 s = s := by
  rw [motion,Adelic.diag_one,Prod.snd_one,act_one]; rfl

theorem motion_mul (g h : RationalGroup K) (s : Space w) :
    motion w (g*h) s = motion w g (motion w h s) := by
  rw [motion,diag_mul,Prod.snd_mul,act_mul]; rfl

variable (S : EndData U) (n : ℕ)

def stripSet := Adelic.mk U '' S.D

theorem strip_open : IsOpen (stripSet S) := (mk_open U).isOpenMap _ S.op

theorem reaches_strip (x : X U) : ∃ g : RationalGroup K, g • x ∈ stripSet S := by
  obtain ⟨a,rfl⟩ := (mk_open U).surjective x
  exact S.cover a

def localClip : X U → Space w :=
  Quot.lift (trim w S n) (by
    rintro x _ ⟨b,a,h,rfl⟩
    exact (trim_right w S n x b a h).symm)

theorem localClip_action (g : RationalGroup K) {x : X U} (a : x ∈ stripSet S)
    (b : g • x ∈ stripSet S) :
    localClip w S n (g • x) = motion w g (localClip w S n x) := by
  obtain ⟨y,m,rfl⟩ := a
  obtain ⟨z,k,e⟩ := b
  rw [← e]
  rw [act_mk,mk_eq_iff] at e
  exact trim_agrees w S n m k g ⟨_,e.1,e.2,(mul_inv_cancel_left _ _).symm⟩

def clip (x : X U) : Space w :=
  let g := (reaches_strip S x).choose
  motion w g⁻¹ (localClip w S n (g • x))

theorem clip_any (g : RationalGroup K) {x : X U} (h : g • x ∈ stripSet S) :
    clip w S n x = motion w g⁻¹ (localClip w S n (g • x)) := by
  let d := (reaches_strip S x).choose
  have e : (d*g⁻¹) • (g • x) = d • x := by rw [mul_smul,inv_smul_smul]
  have k := localClip_action w S n (d*g⁻¹) h (by rw [e]; exact (reaches_strip S x).choose_spec)
  rw [e] at k
  change motion w d⁻¹ (localClip w S n (d • x)) = _
  rw [k,← motion_mul,inv_mul_cancel_left]

theorem clip_action (g : RationalGroup K) (x : X U) :
    clip w S n (g • x) = motion w g (clip w S n x) := by
  obtain ⟨d,h⟩ := reaches_strip S (g • x)
  rw [clip_any w S n d h,clip_any w S n (d*g) (x := x) (by rw [mul_smul]; exact h),
    ← motion_mul,_root_.mul_inv_rev,mul_inv_cancel_left,mul_smul]

theorem clip_eq {x : X U} (a : x ∈ stripSet S) :
    clip w S n x = localClip w S n x := by
  rw [clip_any w S n 1 (x := x) (by rwa [one_smul]),one_smul,inv_one,motion_one]

end JSP1038.Siegel
#print axioms JSP1038.Siegel.localClip_action
#print axioms JSP1038.Siegel.clip_any
#print axioms JSP1038.Siegel.clip_action
#print axioms JSP1038.Siegel.clip_eq
