import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Group.Matrix
open NumberField Matrix IsDedekindDomain CategoryTheory
open scoped Simplicial MonoidAlgebra
noncomputable section
namespace JSP1038
set_option maxHeartbeats 1200000

variable (K : Type) [Field K] [NumberField K]
abbrev Gf := GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)
abbrev Gi := (v : InfinitePlace K) → GL (Fin 2) v.Completion
abbrev G := Gf K × Gi K
abbrev Level := { U : Subgroup (Gf K) // IsOpen (U : Set (Gf K)) ∧ IsCompact (U : Set (Gf K)) }
variable {K}

def diagonal (a : GL (Fin 2) K) : G K :=
  (GeneralLinearGroup.map (algebraMap K _) a, fun v =>
    GeneralLinearGroup.map (algebraMap K v.Completion) a)

/-- A single positive real dilation for every place. Real determinants have positive sign. -/
def atInfinity (g : Gi K) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ v : InfinitePlace K,
    let A := (g v).val.map (InfinitePlace.Completion.extensionEmbedding v)
    Aᴴ * A = (r ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (v.IsReal → A.det = (r : ℂ)^2)

def ident (U : Level K) (x y : G K) : Prop :=
  ∃ (a : GL (Fin 2) K) (b : G K), b.1 ∈ U.val ∧ atInfinity b.2 ∧ y = diagonal a * x * b

/-- Quot carries the quotient topology. -/
abbrev Y (U : Level K) := Quot (ident U)
def point (U : Level K) (x : G K) : Y U := Quot.mk _ x

abbrev Simplex (n : ℕ) := SimplexCategory.toTop₀.obj ⦋n⦌
abbrev Sing (U : Level K) (n : ℕ) := Simplex n ⟶ TopCat.of (Y U)
abbrev Cochain (U : Level K) (n : ℕ) := Sing U n → ℚ
def coboundary {U : Level K} {n : ℕ} (c : Cochain U n) : Cochain U (n+1) :=
  fun s => ∑ i : Fin (n+2), (-1 : ℚ)^i.val * c (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ s)

structure Generator (K : Type) [Field K] [NumberField K] where
  U : Level K
  n : ℕ
  c : Cochain U n
  closed : coboundary c = 0

abbrev RingG (K : Type) [Field K] [NumberField K] := MonoidAlgebra ℂ (Gf K)
abbrev Free (K : Type) [Field K] [NumberField K] := Generator K →₀ RingG K
def gen (x : Generator K) : Free K := Finsupp.single x 1

/-- Presentation of the complexified colimit as a left group algebra module.
At g = 1 the last relation is ordinary pullback. -/
inductive Relation (K : Type) [Field K] [NumberField K] : Free K → Prop
  | add {U : Level K} {n : ℕ} (a b : Cochain U n) (ha hb hab) :
      Relation K (gen ⟨U,n,a+b,hab⟩ - gen ⟨U,n,a,ha⟩ - gen ⟨U,n,b,hb⟩)
  | scale {U : Level K} {n : ℕ} (r : ℚ) (a : Cochain U n) (ha hr) :
      Relation K (gen ⟨U,n,r • a,hr⟩ - algebraMap ℂ (RingG K) (r : ℂ) • gen ⟨U,n,a,ha⟩)
  | exactClass {U : Level K} {n : ℕ} (b : Cochain U n) (h) :
      Relation K (gen ⟨U,n+1,coboundary b,h⟩)
  | pull {U V : Level K} {n : ℕ} (g : Gf K) (hv : ∀ u ∈ V.val, g⁻¹ * u * g ∈ U.val)
      (p : TopCat.of (Y V) ⟶ TopCat.of (Y U))
      (hp : ∀ x : G K, p (point V x) = point U (x * (g,1)))
      (a : Cochain U n) (ha hpull) :
      Relation K (gen ⟨V,n,(fun s => a (s ≫ p)),hpull⟩ -
        MonoidAlgebra.of ℂ (Gf K) g • gen ⟨U,n,a,ha⟩)

def relations (K : Type) [Field K] [NumberField K] : Submodule (RingG K) (Free K) :=
  Submodule.span _ {x | Relation K x}

abbrev Tower (K : Type) [Field K] [NumberField K] := Free K ⧸ relations K

/-- The precise representation-theoretic conclusion, once the finite part is identified. -/
def Occurs {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (Gf K) V) : Prop :=
  ∃ j : π.asModule →ₗ[RingG K] Tower K, Function.Injective j

end JSP1038
