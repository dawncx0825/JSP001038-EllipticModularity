import JSP1038.Partition

/-! Separate gluing in the archimedean variables from invariance under a
finite level. Local constancy in the finite variable alone would not imply
constancy on the entire right coset. -/
noncomputable section
namespace JSP1038.Adelic.Sections.ArchComplex
open Filter Topology Function
set_option maxHeartbeats 3500000
variable {K : Type} [Field K] [NumberField K] {U : Level K} {A : ArchComplex K} {k : ℕ}

structure SliceChart (A : ArchComplex K) (U : Level K) (k : ℕ) (w : Cutoff U) where
  B : Type
  [ab : AddCommGroup B]
  [mod : Module ℂ B]
  read : (A.X k : Type) →ₗ[ℂ] (Gi K → B)
  faithful : Injective read
  pull : ∀ γ v x, read ((A.X k).ρ γ v) x = read v ((diagonal γ⁻¹).2 * x)
  glue : ∀ f : Gi K → B, (∀ x, ∃ v, ∀ᶠ y in 𝓝 x, ∀ b : Gi K, atInfinity b →
    read v (y*b) = f (y*b)) → f ∈ Set.range read
  scale : ∀ (a : Gf K) v, ∃ u, ∀ x, read u x = w.w (Adelic.mk U (a,x)) • read v x

attribute [instance] SliceChart.ab SliceChart.mod

namespace SliceChart
variable {w : Cutoff U} (C : SliceChart A U k w)

def ev : sectionRep U (A.X k) →ₗ[ℂ] (G K → C.B) where
  toFun f x := C.read (f.val x.1) x.2
  map_add' f g := funext fun x => congrFun (map_add C.read (f.val x.1) (g.val x.1)) x.2
  map_smul' c f := funext fun x => congrFun (map_smul C.read c (f.val x.1)) x.2

theorem inj : Injective C.ev := by
  intro f g h
  apply Subtype.ext
  funext a
  apply C.faithful
  funext x
  exact congrFun h (a,x)

theorem left (γ : RationalGroup K) (v : sectionRep U (A.X k)) (x : G K) :
    C.ev ((sectionRep U (A.X k)).ρ γ v) x = C.ev v (diagonal γ⁻¹ * x) :=
  C.pull γ (v.val ((diagonal γ⁻¹).1 * x.1)) x.2

theorem right (v : sectionRep U (A.X k)) (a b : Gf K) (h : a⁻¹ * b ∈ U.val) (x : Gi K) :
    C.ev v (a,x) = C.ev v (b,x) :=
  congrFun (congrArg C.read (v.property a b h)) x

theorem same_base (a b : Gf K) (h : a⁻¹ * b ∈ U.val) (x : Gi K) :
    Adelic.mk U (a,x) = Adelic.mk U (b,x) := by
  apply (mk_eq_iff U _ _).mpr
  refine ⟨h,?_⟩
  change atInfinity (x⁻¹ * x)
  rw [inv_mul_cancel]
  exact (rightGroup U).one_mem.2

theorem assemble (f : G K → C.B)
    (hr : ∀ a b : Gf K, a⁻¹ * b ∈ U.val → ∀ x : Gi K, f (a,x) = f (b,x))
    (hs : ∀ a : Gf K, (fun x : Gi K => f (a,x)) ∈ Set.range C.read) :
    f ∈ Set.range C.ev := by
  choose v hv using hs
  refine ⟨⟨v,?_⟩,funext fun x => congrFun (hv x.1) x.2⟩
  intro a b hab
  apply C.faithful
  rw [hv,hv]
  exact funext (hr a b hab)

theorem multiply (v : sectionRep U (A.X k)) :
    ∃ u, ∀ x, C.ev u x = w.w (Adelic.mk U x) • C.ev v x := by
  let f : G K → C.B := fun x => w.w (Adelic.mk U x) • C.ev v x
  have hr : ∀ a b : Gf K, a⁻¹ * b ∈ U.val → ∀ x : Gi K, f (a,x) = f (b,x) := by
    intro a b h x
    unfold f
    rw [same_base a b h x,C.right v a b h x]
  have hs (a : Gf K) : (fun x : Gi K => f (a,x)) ∈ Set.range C.read := by
    obtain ⟨u,hu⟩ := C.scale a (v.val a)
    exact ⟨u,funext hu⟩
  obtain ⟨u,hu⟩ := C.assemble f hr hs
  exact ⟨u,congrFun hu⟩

end SliceChart
end JSP1038.Adelic.Sections.ArchComplex
#print axioms JSP1038.Adelic.Sections.ArchComplex.SliceChart.assemble
#print axioms JSP1038.Adelic.Sections.ArchComplex.SliceChart.multiply
