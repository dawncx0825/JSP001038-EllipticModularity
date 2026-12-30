import FlatCoordinates

noncomputable section
namespace JSP1038.Flat.Coordinates
open CategoryTheory Adelic Adelic.Sections
open scoped Classical
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type} {C : Domain E} (P : Coordinates K C I)

local instance (n : ℕ) : AddCommGroup (I → C.forms n) := Module.addCommMonoidToAddCommGroup ℂ

abbrev model (n : ℕ) : Adelic.Sections.Mod K :=
  Rep.of (X := I → C.forms n) (P.rho n)

def delta (n : ℕ) : P.model n ⟶ P.model (n+1) :=
  Rep.ofHom ⟨{
    toFun := fun a i => C.d n (a i)
    map_add' := fun a b => funext fun i => map_add (C.d n) (a i) (b i)
    map_smul' := fun c a => funext fun i => map_smul (C.d n) c (a i) },
    fun γ => LinearMap.ext fun a => funext fun i =>
      (P.change γ).pull_d (a (P.perm γ i))⟩

def eval : (I → C.forms 0) →ₗ[ℂ] (Gi K → ℂ) where
  toFun a x := C.scalar (a (P.tag x)) (P.pos x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
theorem injective : Function.Injective P.eval := by
  intro a b h
  funext i
  apply C.eq_inside
  intro y hy
  obtain ⟨x,rfl,rfl⟩ := P.onto i y hy
  have e : C.scalar (a (P.tag x)) (P.pos x) = C.scalar (b (P.tag x)) (P.pos x) := congrFun h x
  rw [C.recover (a _),C.recover (b _)]
  exact congrArg (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)) e

def complex : ArchComplex K where
  X := P.model
  d := P.delta
  sq n a := funext fun i => C.square (a i)
  poincare n a h := by
    have e (i : I) : a i ∈ Set.range (C.d n) :=
      C.poincare (a i) (congrFun h i)
    choose b hb using e
    exact ⟨b,funext hb⟩
  ev := P.eval
  inj := P.injective
  left γ a x := by
    change C.scalar ((P.change γ).pull 0 (a (P.perm γ (P.tag x)))) (P.pos x) =
      C.scalar (a (P.tag ((diagonal γ⁻¹).2 * x))) (P.pos ((diagonal γ⁻¹).2 * x))
    rw [P.tag_left,P.pos_left,(P.change γ).pull_scalar _ (P.mem x)]
  kernel a h x y e := by
    change C.scalar (a (P.tag x)) (P.pos x) = C.scalar (a (P.tag y)) (P.pos y)
    rw [P.signs x y e]
    exact C.degree_zero _ (congrFun h (P.tag y)) (P.mem x) (P.mem y)
  constants f h := by
    choose r hr using P.all_tags
    refine ⟨fun i => C.constant (f (r i)),funext (fun i => C.constant_closed _),?_⟩
    funext x
    exact (C.constant_eval _ (P.mem x)).trans (h _ _ (P.separate _ _ (hr _)))

end JSP1038.Flat.Coordinates
#print axioms JSP1038.Flat.Coordinates.complex
