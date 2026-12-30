import AdjointDivergence
import AdjointFamily
import AdjointInvariance
import AmbientAxes
import AmbientClosed
import AmbientGenerators
import AmbientHorizontal
import AxisPaths
import AxisWeight
import CompactCoordinates
import CompactFactors
import CompactRestriction
import ComplexClosed
import ComplexDirections
import ComplexLowest
import ComplexRead
import CuspPullback
import CyclicTests
import DecayCover
import DecayDerivative
import DecayModerate
import Detection
import DirectCore
import DirectLLC
import DirectTate
import ExteriorOrder
import FiberIntegral
import FiberMean
import FiberNull
import FiberSpecial
import FiniteAlternating
import FlowCoordinates
import FlowFactor
import FlowWeight
import FrameParseval
import Functoriality.Statements.ArchimedeanWeilGroups.WeightVectors
import GermAction
import HeightFixed
import HeightUniform
import JSP1038.AdelicForms
import LocalGerm
import OrbitAxes
import RationalSlice
import RealClosed
import RealDirections
import RealLowest
import Results.AllFields.AbelianVarieties.Statement
import Results.AllFields.RestrictedTensorProducts.Main
import Results.AllFields.WeilDeligne.Statement
import ScalarContinuity
import ScalarSeries
import SeriesTransfer
import SiegelBetti
import SinglePlace
import SliceAverage
import SliceContinuity
import SlotCancellation
import SmoothDilation
import SmoothEvaluation
import SplitAlternation
import TraceTransport
import TriangularClasses
import TriangularCycles
import TriangularDescent
import TriangularHorizontal
import TriangularMixed
import EvaluationLaws

-- Use the same subtype decision procedure for complex places as SeriesTransfer.
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

-- ArchWeights
section UnitArchWeights

/-! At every archimedean embedding, identify the two characters of the
complex subgroup using the same Tate representation and coefficient map. -/
noncomputable section
namespace JSP1038.Direct
open Matrix MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity (IsTate)
open LocalCorrespondence (IsLocalLanglandsData)
set_option maxHeartbeats 4800000
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

omit [NumberField K] in
theorem extend (ι : PadicAlgCl ℓ ≃+* ℂ) (τ : K →+* ℂ) :
    ∃ e : AlgebraicClosure K →+* PadicAlgCl ℓ, Place.under ι e = τ := by
  let j := ι.symm.toRingHom.comp τ
  let : Algebra K (PadicAlgCl ℓ) := j.toAlgebra
  let f : AlgebraicClosure K →ₐ[K] PadicAlgCl ℓ := IsAlgClosed.lift
  refine ⟨f.toRingHom,?_⟩
  ext x
  change ι (f (algebraMap K (AlgebraicClosure K) x)) = τ x
  rw [f.commutes]
  exact ι.apply_symm_apply _

def ArchType (ψ : AutomorphicRepresentation.Fam K 2) : Prop :=
  ∀ τ, ∃ b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
    Place.IsHodgeBasis (ψ.inf τ) b ![0,1] ![1,0]

theorem arch_type {rec : LocalCorrespondence.Rec} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {E : Curve K} {ψ : AutomorphicRepresentation.Fam K 2}
    {D : MainClauses.ArithmeticGeometry.Field.Factors K}
    (m : AbelGeometry.IsEtaleModular ε rec (abelian E) 1 ψ D)
    {ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ)}
    (t : IsTate (abelian E) ρ) {ι : PadicAlgCl ℓ ≃+* ℂ}
    (h : Place.IsCompatible rec ι (dual ρ) ψ) : ArchType ψ := by
  have g := (m.modular.galois ℓ ι ρ t).2.2.1 (dual ρ) (m.cohomology ℓ ρ t).2
  have intrinsic := ((g.factors D).mpr rfl).1
  intro τ
  obtain ⟨e,he⟩ := extend ι τ
  obtain ⟨⟨b,p,q,hb⟩,hp⟩ := h.hodgeTate τ
  have wt := ((hp b p q hb e _).1 he).mp (intrinsic.weights e)
  rw [m.modular.hodge] at wt
  have hs := (h.pure 1 g.geometric.2).2 τ b p q hb
  have pair (a : ℤ) (ha : a = 0 ∨ a = 1) : ∃ i, p i = a := by
    have hm : a ∈ Finset.univ.val.map p := by
      rw [← wt]
      simp [ha]
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hm
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := pair 0 (Or.inl rfl)
  obtain ⟨j,hj⟩ := pair 1 (Or.inr rfl)
  have ne : i ≠ j := by intro e; subst j; omega
  let u : Fin 2 → Fin 2 := ![i,j]
  have hinj : Function.Injective u := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [u,ne,ne.symm]
  let s := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hinj)
  have ps (a : Fin 2) : p (s a) = ![0,1] a := by
    change p (u a) = _
    fin_cases a
    · exact hi
    · exact hj
  have qs (a : Fin 2) : q (s a) = ![1,0] a := by
    have z := hs (s a)
    rw [ps] at z
    fin_cases a <;> simp at z ⊢ <;> omega
  refine ⟨b.reindex s.symm,?_⟩
  intro x z hx a
  simpa only [Module.Basis.reindex_apply,Equiv.symm_symm,ps,qs] using hb x z hx (s a)
end JSP1038.Direct
#print axioms JSP1038.Direct.extend
#print axioms JSP1038.Direct.arch_type
end
end UnitArchWeights

-- ArchParameters
section UnitArchParameters

/-! Match the Hodge basis with any ordered basis used to define gln's
archimedean correspondence. The order at a complex place may be reversed. -/
noncomputable section
namespace JSP1038.Direct
open ArchimedeanLanglandsParameter
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.WeightVectorBasis
open MainClauses.ArithmeticGeometry Matrix
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [NumberField K] {ψ : AutomorphicRepresentation.Fam K 2}

theorem characters (z : ℂˣ) :
    complexQuasiCharacter 1 (-1/2) z = (star (z : ℂ))⁻¹ ∧
    complexQuasiCharacter (-1) (-1/2) z = (z : ℂ)⁻¹ := by
  have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero
  have hz := z.ne_zero
  have hc : star (z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hm : (z : ℂ) * star (z : ℂ) = (‖(z : ℂ)‖ : ℂ)^2 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp only [complexQuasiCharacter,show (2 : ℂ) * (-1 / 2) = -1 by norm_num,
    Complex.cpow_neg_one,_root_.zpow_one,_root_.zpow_neg_one]
  constructor
  · field_simp
    exact hm
  · field_simp

def Signs (l : Fin 2 → ℤ) : Prop :=
  (l 0 = 1 ∧ l 1 = -1) ∨ (l 0 = -1 ∧ l 1 = 1)

theorem ordered (h : ArchType ψ) (τ : K →+* ℂ)
    {b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ)} {l : Fin 2 → ℤ} {u : Fin 2 → ℂ}
    (hb : IsOrderedWeightBasis (ψ.inf τ) b l u) :
    Signs l ∧ u = fun _ => -1/2 := by
  obtain ⟨c,hc⟩ := h τ
  let w := fun i => (l i,u i)
  have hw : ∀ i, IsWeilWeightVector (ψ.inf τ) (w i) (b i) :=
    fun i z => hb.1 (toW τ z) z i rfl
  have hit (i : Fin 2) : ∃ a, w a = (![1,-1] i,-1/2) := by
    have hv : IsWeilWeightVector (ψ.inf τ) (![1,-1] i,-1/2) (c i) := by
      intro z
      rw [hc (toW τ z) z rfl]
      fin_cases i <;> simp [(characters z).1,(characters z).2]
    by_contra! he
    apply c.ne_zero i
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun a => coord_zero hw hv (he a)
  obtain ⟨i,hi⟩ := hit 0
  obtain ⟨j,hj⟩ := hit 1
  fin_cases i <;> fin_cases j <;> simp [w] at hi hj
  · omega
  · exact ⟨.inl ⟨hi.1,hj.1⟩,funext fun a => by fin_cases a; exact hi.2; exact hj.2⟩
  · exact ⟨.inr ⟨hj.1,hi.1⟩,funext fun a => by fin_cases a; exact hj.2; exact hi.2⟩
  · omega

end JSP1038.Direct
#print axioms JSP1038.Direct.ordered
end
end UnitArchParameters

-- ArchModels
section UnitArchModels

/-! Specialize both archimedean correspondences for the very same components
whose finite factors are used in the restricted product. -/
noncomputable section
namespace JSP1038.Direct
open MainClauses.ArithmeticGeometry.FlathDecomposition
open ArchimedeanLanglandsParameter Matrix
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K] {ψ : AutomorphicRepresentation.Fam K 2}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}

def realSeries (e : Fin 2 → ℕ) : Set (GL (Fin 2) ℝ → ℂ) :=
  {f | f ∈ principalSeries (fun a => realQuasiCharacter (e a) (![0,-1] a)) ∧
    DiscreteSeriesBlockCondition 0 1 1 f}

def complexSeries (l : Fin 2 → ℤ) : Set (GL (Fin 2) ℂ → ℂ) :=
  principalSeries (fun a => complexQuasiCharacter (l a) (-1/2))

def Models (c : Components K 2) : Prop :=
  (∀ w, ∃ e : Fin 2 → ℕ, e 0 % 2 = e 1 % 2 ∧
    HasNonzeroGKModuleMap (.id _) (c.re w).N (c.re w).Q ⊥ (realSeries e)) ∧
  (∀ w, ∃ l, Signs l ∧
    HasNonzeroGKModuleMap (.id _) (c.co w).N (c.co w).Q ⊥ (complexSeries l))

theorem models (M : Realization.Model r π ψ) (h : ArchType ψ) : Models M.c := by
  constructor
  · intro w
    obtain ⟨b,l,u,e,x,_,hb,s,H⟩ := M.recData.2.1 w
    obtain ⟨sg,rfl⟩ := ordered h _ hb
    have hl : l 0 = 1 ∧ l 1 = -1 := by
      rcases sg with p | p
      · exact p
      · obtain ⟨a,ha,_⟩ := (s 0).2.2 (by omega)
        omega
    obtain ⟨a,ha,_,ho⟩ := (s 0).2.1 (by omega)
    have ea : a = 1 := by omega
    subst a
    refine ⟨e,?_,?_⟩
    · obtain ⟨k,hk⟩ := ho
      omega
    have mu (i : Fin 2) : (-1/2 : ℂ) + (l i : ℂ) / 2 = ![0,-1] i := by
      fin_cases i <;> norm_num [hl.1,hl.2]
    have ds (f : GL (Fin 2) ℝ → ℂ) :
        (∀ i j : Fin 2, j.val = i.val + 1 → 0 < l i → DiscreteSeriesBlockCondition i j (l i) f) ↔
        DiscreteSeriesBlockCondition 0 1 1 f := by
      constructor
      · intro t
        simpa only [hl.1] using t 0 1 rfl (by omega)
      · intro t i j hij _
        have hi : i = 0 := by omega
        have hj : j = 1 := by omega
        rw [hi,hj,hl.1]
        exact t
    simpa only [realSeries,mu,ds] using H
  · intro w
    obtain ⟨b,l,u,hb,H⟩ := M.recData.2.2 w
    obtain ⟨sg,rfl⟩ := ordered h _ hb
    exact ⟨l,sg,H⟩

end JSP1038.Direct
#print axioms JSP1038.Direct.models
end
end UnitArchModels

-- LocalTests
section UnitLocalTests

/-! Use the nonzero maps furnished by the same local parameters.
The two outstanding local constructions concern only standard modules. -/
noncomputable section
namespace JSP1038.Direct
open JSP1038.Compact Tangent MainClauses.ArithmeticGeometry.FlathDecomposition
set_option maxHeartbeats 5000000
variable {K : Type} [Field K] [NumberField K] {ψ : AutomorphicRepresentation.Fam K 2}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}

structure StandardTests where
  real : ∀ e : Fin 2 → ℕ, e 0 % 2 = e 1 % 2 → Tests (maps symmetric) (realSeries e)
  complex : ∀ l, Signs l → Tests (induced torus weight adjoint) (complexSeries l)

theorem local_tests (M : Realization.Model r π ψ) (h : Models M.c)
    (t : StandardTests) : Nonempty (Probe.Local M.infinity) := by
  have hr (w : Rv K) : ∃ j : (arch K).RW w →ₗ[ℂ] M.infinity (.inl w),
      Function.Injective j := by
    obtain ⟨e,he,H⟩ := h.1 w
    obtain ⟨j,hj,_⟩ := quotient_test (L := M.c.re w) (t.real e he) H
    exact ⟨j,hj⟩
  have hc (w : Cv K) : ∃ j : (arch K).CW w →ₗ[ℂ] M.infinity (.inr w),
      Function.Injective j := by
    obtain ⟨l,hl,H⟩ := h.2 w
    obtain ⟨j,hj,_⟩ := quotient_test (L := M.c.co w) (t.complex l hl) H
    exact ⟨j,hj⟩
  choose f hf using hr
  choose g hg using hc
  exact ⟨⟨f,g,fun i _ _ e => congrArg Probe.realEval (hf i e),
    fun i _ _ e => congrArg Probe.complexEval (hg i e)⟩⟩

end JSP1038.Direct
#print axioms JSP1038.Direct.local_tests
end
end UnitLocalTests

-- StandardVectors
section UnitStandardVectors

/-! Explicit complex standard-module tests; only cyclicity is still needed
to descend to the local irreducible quotient. -/
noncomputable section
namespace JSP1038.Direct
open Tangent JSP1038.Compact ComplexVector
set_option maxHeartbeats 4500000

def complexLowest (l : Fin 2 → ℤ) : Functions ℂ :=
  if l 0 = 1 then vector (RingHom.id ℂ) 1 else vector (starRingEnd ℂ) 0

def orderElement (l : Fin 2 → ℤ) : SU := if l 0 = 1 then 1 else weyl

theorem complex_lowest (l : Fin 2 → ℤ) (hl : Signs l) :
    (∀ c : ℂ, c • complexLowest l ∈ complexSeries l) ∧
    ∀ g, complexLowest l (asGL g) = view (orderElement l) unitVector g := by
  rcases hl with h|h
  · have e : l = ![1,-1] := by funext i; fin_cases i; exact h.1; exact h.2
    subst l
    exact ⟨fun c => (both c).1,fun g => (compact g).1⟩
  · have e : l = ![-1,1] := by funext i; fin_cases i; exact h.1; exact h.2
    subst l
    exact ⟨fun c => (both c).2,fun g => (compact g).2⟩

def complexLift (l : Fin 2 → ℤ) : CW →ₗ[ℂ] Functions ℂ :=
  line.toLinearMap.smulRight (complexLowest l)

theorem complex_lift (l : Fin 2 → ℤ) (hl : Signs l) :
    Function.Injective (complexLift l) ∧
    (∀ x, complexLift l x ∈ complexSeries l) ∧
    ∀ x g, complexLift l x (asGL g) = view (orderElement l) x g := by
  obtain ⟨m,p⟩ := complex_lowest l hl
  have val (x : CW) (g : SU) :
      complexLift l x (asGL g) = view (orderElement l) x g := by
    change line x * complexLowest l (asGL g) = _
    rw [p]
    exact (congrFun (map_smul (view (orderElement l)) (line x) unitVector).symm g).trans
      (congrFun (congrArg (view (orderElement l)) (expand x)) g)
  refine ⟨?_,fun x => m (line x),val⟩
  intro x y h
  apply view_inj (orderElement l)
  funext g
  rw [← val,← val,h]

def tests_of_modes
    (a : ∀ e : Fin 2 → ℕ, e 0 % 2 = e 1 % 2 → Ladder (realSeries e))
    (b : ∀ l, Signs l → Generates (complexSeries l) (complexLowest l)) : StandardTests where
  real e h := (a e h).tests
  complex l h := complexTests _ (complex_lowest l h).1 (b l h)

theorem probes_of_modes {K : Type} [Field K] [NumberField K]
    {ψ : AutomorphicRepresentation.Fam K 2} {r : LocalCorrespondence.Rec}
    {π : AutomorphicRepresentation.Rep K 2} (M : Realization.Model r π ψ)
    (h : Models M.c)
    (a : ∀ e : Fin 2 → ℕ, e 0 % 2 = e 1 % 2 → Ladder (realSeries e))
    (b : ∀ l, Signs l → Generates (complexSeries l) (complexLowest l)) :
    Nonempty (Probe.Local M.infinity) := local_tests M h (tests_of_modes a b)
end JSP1038.Direct
#print axioms JSP1038.Direct.complex_lift
#print axioms JSP1038.Direct.probes_of_modes
end
end UnitStandardVectors

-- RealizedTests
section UnitRealizedTests

/-! Genuine local factors for the selected model. Retain the intertwiner
and its action on every chosen test vector in the actual subquotient. -/
noncomputable section
namespace JSP1038.Direct
open Matrix Tangent JSP1038.Compact Series
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped TensorProduct
set_option maxHeartbeats 6400000

theorem real_series_eq {e : Fin 2 → ℕ} (h : e 0 % 2 = e 1 % 2) :
    realSeries e = (moduleR e : Set (Functions ℝ)) := Set.ext fun f => (real_mem h f).symm

def tests : StandardTests where
  real e h := by
    rw [real_series_eq h]
    exact RealVector.tests h
  complex l h := complexTests _ (complex_lowest l h).1 (by
    rcases h with p|p
    · have e : l = ![1,-1] := by funext i; fin_cases i; exact p.1; exact p.2
      subst l
      exact ComplexVector.plus
    · have e : l = ![-1,1] := by funext i; fin_cases i; exact p.1; exact p.2
      subst l
      exact ComplexVector.minus)

variable {𝕜 : Type} [RCLike 𝕜] {D : Type} [AddCommGroup D] [Module ℂ D]
variable {S : Set (Functions 𝕜)}

def InducedBy (L : IrreducibleGKModule 𝕜 2) (p : D →ₗ[ℂ] Functions 𝕜)
    (source : Set (Functions 𝕜)) (j : D →ₗ[ℂ] (L.Q ⧸ L.N.submoduleOf L.Q)) : Prop :=
  ∃ T : Functions 𝕜 →ₗ[ℂ] Functions 𝕜, (∃ f ∈ source, T f ∉ L.N) ∧
    (∀ f ∈ source, T f ∈ L.Q ∧ ∀ o, T (act (.id _) o f) - act (.id _) o (T f) ∈ L.N) ∧
    ∀ d, ∃ h : T (p d) ∈ L.Q, j d = (L.N.submoduleOf L.Q).mkQ ⟨T (p d),h⟩

theorem descend (L : IrreducibleGKModule 𝕜 2) (p : Tests D S)
    (h : HasNonzeroGKModuleMap (.id _) L.N L.Q ⊥ S) :
    ∃ j : D →ₗ[ℂ] (L.Q ⧸ L.N.submoduleOf L.Q), Function.Injective j ∧ InducedBy L p.test S j := by
  obtain ⟨T,hn,_,he⟩ := h
  let i := (T.comp p.test).codRestrict L.Q (fun d => (he _ (p.mem d)).1)
  refine ⟨(L.N.submoduleOf L.Q).mkQ.comp i,?_,T,hn,he,fun d => ⟨(he _ (p.mem d)).1,rfl⟩⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  by_contra n
  apply survives (L := L) T hn (fun g hg => (he g hg).2) (p.cyclic d n)
  change i d ∈ L.N.submoduleOf L.Q
  exact (Submodule.Quotient.mk_eq_zero (L.N.submoduleOf L.Q)).mp hd

variable {K : Type} [Field K] [NumberField K] {ψ : AutomorphicRepresentation.Fam K 2}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable (M : Realization.Model r π ψ)

def FromSeries (L : Probe.Local M.infinity) : Prop :=
  (∀ w, ∃ e : Fin 2 → ℕ, e 0 % 2 = e 1 % 2 ∧
    InducedBy (M.c.re w) (RealVector.lift (e 0)) (realSeries e) (L.real w)) ∧
  (∀ w, ∃ l, Signs l ∧
    InducedBy (D := JSP1038.Direct.CW) (M.c.co w) (JSP1038.Direct.complexLift l) (complexSeries l) (L.complex w))

theorem probe (h : Models M.c) :
    ∃ L : Probe.Local M.infinity, FromSeries M L ∧ Function.Injective L.globalMap := by
  have hr (w : Rv K) :
      ∃ j : (arch K).RW w →ₗ[ℂ] M.infinity (.inl w), Function.Injective j ∧
        ∃ e : Fin 2 → ℕ, e 0 % 2 = e 1 % 2 ∧
          InducedBy (M.c.re w) (RealVector.lift (e 0)) (realSeries e) j := by
    obtain ⟨e,p,H⟩ := h.1 w
    rw [real_series_eq p] at H
    obtain ⟨j,hj,d⟩ := descend (M.c.re w) (RealVector.tests p) H
    refine ⟨j,hj,e,p,?_⟩
    rw [real_series_eq p]
    exact d
  have hc (w : Cv K) :
      ∃ j : (arch K).CW w →ₗ[ℂ] M.infinity (.inr w), Function.Injective j ∧
        ∃ l, Signs l ∧ InducedBy (D := JSP1038.Direct.CW) (M.c.co w) (JSP1038.Direct.complexLift l) (complexSeries l) j := by
    obtain ⟨l,p,H⟩ := h.2 w
    obtain ⟨j,hj,d⟩ := descend (M.c.co w) (tests.complex l p) H
    exact ⟨j,hj,l,p,d⟩
  choose f hf df using hr
  choose g hg dg using hc
  let L : Probe.Local M.infinity := ⟨f,g,fun i _ _ a => congrArg Probe.realEval (hf i a),
    fun i _ _ a => congrArg Probe.complexEval (hg i a)⟩
  exact ⟨L,⟨df,dg⟩,L.global_inj⟩

end JSP1038.Direct
#print axioms JSP1038.Direct.tests
#print axioms JSP1038.Direct.probe
end
end UnitRealizedTests

-- GlobalActions
section UnitGlobalActions

/-! A common map from each standard module to the local quotient gives the
chosen vector and intertwines all single-place actions after insertion into
the global tensor. It does not depend on the other places. -/
noncomputable section
namespace JSP1038.Direct
open Matrix PiTensorProduct AutomorphicRepresentation Filter Realization.Model
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 6800000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} (M : Realization.Model r π ψ)
variable (L : Probe.Local M.infinity)

theorem real_actions (d : FromSeries M L) (w : RealPlace K) :
    ∃ (e : Fin 2 → ℕ) (J : Functions ℝ →ₗ[ℂ] M.infinity (.inl w)),
      e 0 % 2 = e 1 % 2 ∧
      (∀ x, J (RealVector.lift (e 0) x) = L.real w x) ∧
      ∀ (y : ∀ p, M.c.V p), (∀ᶠ p in cofinite, y p = M.e p) →
        ∀ f ∈ realSeries e, ∀ o : Operator ℝ,
          insert M y (.inr (.inl w)) (J (act (.id _) o f)) =
            act (realPlaceEmbedding₂ w) o (insert M y (.inr (.inl w)) (J f)) := by
  obtain ⟨e,par,T,_,h,k⟩ := d.1 w
  obtain ⟨J,eq,tr⟩ := extend_series (L := M.c.re w) T h
  refine ⟨e,J,par,?_,?_⟩
  · intro x
    obtain ⟨a,b⟩ := k x
    exact (eq _ a).trans b.symm
  · intro y hy f hf o
    obtain ⟨a,b,u,v,t⟩ := tr f hf o
    exact (congrArg (insert M y (.inr (.inl w))) t).trans
      ((real_transfer M w y hy o a b u).trans
        (congrArg (fun z => act (realPlaceEmbedding₂ w) o (insert M y (.inr (.inl w)) z)) v.symm))

theorem complex_actions (d : FromSeries M L) (w : ComplexPlace K) :
    ∃ (l : Fin 2 → ℤ) (J : Functions ℂ →ₗ[ℂ] M.infinity (.inr w)),
      Signs l ∧
      (∀ x, J (complexLift l x) = L.complex w x) ∧
      ∀ (y : ∀ p, M.c.V p), (∀ᶠ p in cofinite, y p = M.e p) →
        ∀ f ∈ complexSeries l, ∀ o : Operator ℂ,
          insert M y (.inr (.inr w)) (J (act (.id _) o f)) =
            act (complexPlaceAdelicEmbedding w) o (insert M y (.inr (.inr w)) (J f)) := by
  obtain ⟨l,par,T,_,h,k⟩ := d.2 w
  obtain ⟨J,eq,tr⟩ := extend_series (L := M.c.co w) T h
  refine ⟨l,J,par,?_,?_⟩
  · intro x
    obtain ⟨a,b⟩ := k x
    exact (eq _ a).trans b.symm
  · intro y hy f hf o
    obtain ⟨a,b,u,v,t⟩ := tr f hf o
    exact (congrArg (insert M y (.inr (.inr w))) t).trans
      ((complex_transfer M w y hy o a b u).trans
        (congrArg (fun z => act (complexPlaceAdelicEmbedding w) o (insert M y (.inr (.inr w)) z)) v.symm))

theorem smooth_insert (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p)
    (w : Place K) (x : M.c.V w) :
    SmoothScalar (normalize (fun z : Slice K => insert M y w x z.val)) := by
  apply smooth_aut
  apply π.aut
  rw [← M.onto]
  refine ⟨_,Submodule.subset_span ⟨Function.update y w x,?_,rfl⟩,rfl⟩
  filter_upwards [hy,Filter.eventually_cofinite_ne w] with p h hp
  rw [Function.update_of_ne hp,h]

end JSP1038.Direct
#print axioms JSP1038.Direct.real_actions
#print axioms JSP1038.Direct.complex_actions
#print axioms JSP1038.Direct.smooth_insert
end
end UnitGlobalActions

-- GlobalLadder
section UnitGlobalLadder

/-! The actual global cusp functions with all other factors fixed inherit
the compact action and the two-sided differential recurrence. -/
noncomputable section
namespace JSP1038.Direct
open Matrix PiTensorProduct AutomorphicRepresentation Filter Realization.Model RealVector
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 7700000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} (M : Realization.Model r π ψ)
variable (L : Probe.Local M.infinity)

def insertLinear (y : ∀ p, M.c.V p) (w : Place K) : M.c.V w →ₗ[ℂ] AdelicFunction K 2 :=
  M.T.comp ((tprod ℂ (s := M.fiber)).toLinearMap y w)

theorem real_ladder (d : FromSeries M L) (w : RealPlace K)
    (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p) :
    ∃ (a : ℕ) (F : Functions ℝ →ₗ[ℂ] AdelicFunction K 2),
      (∀ x, F (RealVector.lift a x) = insert M y (.inr (.inl w)) (L.real w x)) ∧
      (∀ f, SmoothScalar (normalize (fun z : Slice K => F f z.val))) ∧
      ∀ i n,
        (∀ k : UnitaryMatrices 2 ℝ,
          rt (realPlaceEmbedding₂ w k.val) (F (wave a i n)) =
            (delta a k.val.val.det * (z i k.val.val ^ 2)^(n+1)) •
              F (wave a (if k.val.val.det = 1 then i else !i) n)) ∧
        RamanujanSelberg.lie (realPlaceEmbedding₂ w) (!![1,0;0,-1] : R) (F (wave a i n)) =
          ((n : ℂ)+2) • F (wave a i (n+1)) - (n : ℂ) • F (wave a i (n-1)) := by
  obtain ⟨e,parMap,p,b,h⟩ := real_actions M L d w
  let F := (insertLinear M y (.inr (.inl w))).comp parMap
  refine ⟨e 0,F,fun x => congrArg (insert M y (.inr (.inl w))) (b x),
    fun f => smooth_insert M y hy _ (parMap f),fun i n => ?_⟩
  have mem : wave (e 0) i n ∈ realSeries e := by
    rw [real_series_eq p]
    exact in_block p i n
  have actF (o : Operator ℝ) : act (realPlaceEmbedding₂ w) o (F (wave (e 0) i n)) =
      F (act (.id _) o (wave (e 0) i n)) := (h y hy _ mem o).symm
  constructor
  · intro k
    have eq : act (.id _) (.inl k) (wave (e 0) i n) =
        (delta (e 0) k.val.val.det * (z i k.val.val ^ 2)^(n+1)) •
          wave (e 0) (if k.val.val.det = 1 then i else !i) n :=
      funext fun g => RealVector.right _ k.property _ _ _ g.val
    exact (actF (.inl k)).trans ((congrArg F eq).trans (map_smul F _ _))
  · refine (actF (.inr (!![1,0;0,-1] : R))).trans ?_
    change F (RamanujanSelberg.lie (.id _) _ _) = _
    rw [step,map_sub,map_smul,map_smul]

end JSP1038.Direct
#print axioms JSP1038.Direct.real_ladder
end
end UnitGlobalLadder

-- GlobalComplex
section UnitGlobalComplex

/-! The full complex tangent module in the global space, for either
order of the characters. The distinguished tangent still gives L. -/
noncomputable section
namespace JSP1038.Direct.ComplexVector
open Tangent Matrix PiTensorProduct AutomorphicRepresentation Filter Realization.Model Series
open MainClauses.ArithmeticGeometry.FlathDecomposition
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D LocalHarmonicAnalysis.Lr.E
open InducedModule.LocalUniqueMaximal InducedModule.PrincipalSeriesFinGen
open InducedModule.QuotientMapComposite
open scoped Classical TensorProduct
set_option maxHeartbeats 7100000

def model (l : Fin 2 → ℤ) := if l 0 = 1 then plusMap else minusMap

theorem model_top (l : Fin 2 → ℤ) : model l top = complexLowest l := by
  unfold model complexLowest
  split
  · exact first
  · exact second

theorem model_right (l : Fin 2 → ℤ) (X : Mat) (k : UnitaryMatrices 2 ℂ) :
    rt k.val (model l X) = model l (k.val.val * X * star k.val.val) := by
  unfold model
  split
  · exact plus_right X k
  · exact minus_right X k

theorem model_mem (l : Fin 2 → ℤ) (hl : Signs l) (v : Option Bool → ℂ) :
    model l (traceless v) ∈ complexSeries l := by
  have a : model l top ∈ complexSeries l := by
    rw [model_top]
    simpa only [one_smul] using (complex_lowest l hl).1 1
  unfold complexSeries at a ⊢
  rw [complex_eq] at a ⊢
  have b (k : SU) : model l (k.val * top * star k.val) ∈ moduleC l := by
    let u : UnitaryMatrices 2 ℂ := ⟨asGL k,(mem_specialUnitaryGroup_iff.mp k.property).1⟩
    have t := (gkP (par l) _ a).2.2.1 (asGL k)
      (mem_unitaryMaximalCompact.mpr (asGL k).inv_val)
    exact (model_right l top u) ▸ t
  rw [directions,map_add,map_add,map_smul,map_smul,map_smul]
  exact (moduleC l).add_mem ((moduleC l).add_mem ((moduleC l).smul_mem _ a)
    ((moduleC l).smul_mem _ (b weyl))) ((moduleC l).smul_mem _ (b tilt))

variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} (M : Realization.Model r π ψ)
variable (L : Probe.Local M.infinity)

theorem global_directions (d : FromSeries M L) (w : ComplexPlace K)
    (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p) :
    ∃ F : Mat →ₗ[ℂ] AdelicFunction K 2,
      (∀ x, F (line x • top) = insert M y (.inr (.inr w)) (L.complex w x)) ∧
      (∀ X, SmoothScalar (normalize (fun z : Slice K => F X z.val))) ∧
      ∀ v (k : UnitaryMatrices 2 ℂ),
        rt (complexPlaceAdelicEmbedding w k.val) (F (traceless v)) =
          F (k.val.val * traceless v * star k.val.val) := by
  obtain ⟨l,J,p,b,h⟩ := complex_actions M L d w
  let A := (insertLinear M y (.inr (.inr w))).comp J
  refine ⟨A.comp (model l),?_,fun X => smooth_insert M y hy _ (J (model l X)),?_⟩
  · intro x
    rw [LinearMap.comp_apply,map_smul,model_top]
    exact congrArg (insert M y (.inr (.inr w))) (b x)
  · intro v k
    exact (h y hy _ (model_mem l p v) (.inl k)).symm.trans
      (congrArg A (model_right l _ k))

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.model_mem
#print axioms JSP1038.Direct.ComplexVector.global_directions
end
end UnitGlobalComplex

-- DirectFamily
section UnitDirectFamily

/-! Specialize the tensor product and the positive half twist to a single curve.
This is the arithmetic input for descent. No existence of the analytic data
is asserted here. -/
noncomputable section
namespace JSP1038.Direct
open Matrix MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity (IsTate)
open LocalCorrespondence (IsLocalLanglandsData LF)
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K]

def Corresponds (E : Curve K) : Prop :=
    ∃ a ε rec, IsLocalLanglandsData a ε rec ∧
      ∃ (ψ : AutomorphicRepresentation.Fam K 2) (D : MainClauses.ArithmeticGeometry.Field.Factors K)
        (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model rec π ψ),
        AbelGeometry.IsEtaleModular ε rec (abelian E) 1 ψ D ∧ π.Cuspidal ∧ π.Rec rec ψ ∧ ArchType ψ ∧ Models M.c ∧
        Function.Injective M.realize ∧ LinearMap.range M.realize = π.V ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ),
          IsTate (abelian E) ρ ∧ IsIrreducible (dual ρ) ∧
          ∀ ι : PadicAlgCl ℓ ≃+* ℂ, Model.Matching ι (dual ρ) ψ ∧
            Place.IsCompatible rec ι (dual ρ) ψ ∧
            ∀ v, (∃ V, Place.IsWeilDeligneAt (dual ρ) v V) ∧
              ∀ V, Place.IsWeilDeligneAt (dual ρ) v V →
                let σ := LocalParameter.halfTwist (M.c.fin v)
                ∃ B : GL (Fin 2) ℂ,
                  (rec _ 2 σ).N * B.val = B.val * V.N.map ι.toRingHom ∧
                  ∀ w, (rec _ 2 σ).ρ w * B.val =
                    B.val * (LF.nrm (1/2) w • (V.ρ w).map ι.toRingHom)

theorem of_inputs
    (localData : ∃ a ε rec, IsLocalLanglandsData a ε rec)
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (flath : FlathDecomposition.Result)
    (E : Curve K) (he : integralEnd E) : Corresponds E := by
  obtain ⟨a,ε,rec,l⟩ := localData
  obtain ⟨g,ψ,D,m⟩ := modular a ε rec l (abelian E)
  have hg := rank_one E g m.modular.dimension
  subst g
  have side (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
      (ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ)) (h : IsTate (abelian E) ρ) :
      MainClauses.ArithmeticGeometry.Field.IsGaloisSide rec 1 ψ D 0 ι (dual ρ) :=
    (m.modular.galois ℓ ι ρ h).2.2.1 (dual ρ) (m.cohomology ℓ ρ h).2
  have allExp : Model.Isobaric rec ψ Set.univ := by
    obtain ⟨r',d,σ,x,eq,P,S,_,ant,q,u⟩ := m.modular.main.main.isobaric.1
    exact ⟨r',d,σ,x,eq,P,S,fun i => Set.mem_univ _,ant,q,u⟩
  have comp (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
      (ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ)) (h : IsTate (abelian E) ρ) :
      Place.IsCompatible rec ι (dual ρ) ψ :=
    compat a ε rec l ℓ 2 ι (dual ρ) ψ (side ℓ ι ρ h).geometric.1 allExp
      (m.modular.galois ℓ ι ρ h).1
  obtain ⟨ι₂⟩ := coefficient_iso 2
  obtain ⟨ρ₂,h₂⟩ := (m.modular.tate 2).1
  obtain ⟨π,c,r⟩ := (side 2 ι₂ ρ₂ h₂).cuspidal.mp (tate_irred E he ρ₂ h₂)
  obtain ⟨M⟩ := Realization.model flath l c r
  have ht := arch_type m h₂ (comp 2 ι₂ ρ₂ h₂)
  refine ⟨a,ε,rec,l,ψ,D,π,M,m,c,r,ht,models M ht,M.injective,M.range,?_⟩
  intro ℓ hℓ
  obtain ⟨ρ,h⟩ := (m.modular.tate ℓ).1
  have ir := tate_irred E he ρ h
  refine ⟨ρ,h,ir,fun ι => ?_⟩
  have cp := comp ℓ ι ρ h
  refine ⟨(m.modular.galois ℓ ι ρ h).1,cp,fun v => ⟨(cp.character v).1,fun V hv => ?_⟩⟩
  apply M.parameter l v (fun w => (V.ρ w).map ι.toRingHom) (V.N.map ι.toRingHom)
  exact untwisted_parameter LocalCorrespondence.LF.deg (fun w => (V.ρ w).map ι.toRingHom)
    (ψ.fin v).ρ (V.N.map ι.toRingHom) (ψ.fin v).N
    (cp.semisimple (semisimple_of_irred ir) v V hv)

end JSP1038.Direct
#print axioms JSP1038.Direct.of_inputs
end
end UnitDirectFamily

-- Reduced
section UnitReduced

namespace JSP1038.Direct
open MainClauses.ArithmeticGeometry LocalCorrespondence
variable {K : Type} [Field K] [NumberField K]

theorem of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (E : Curve K) (he : integralEnd E) : Corresponds E :=
  of_inputs localData modular compat FlathDecomposition.result E he

end JSP1038.Direct
#print axioms JSP1038.Direct.of_two
end UnitReduced

-- BottomProduct
section UnitBottomProduct

/-! Bottom degree test functions for a single arithmetic family.
The target here is the cuspidal function realization. -/
noncomputable section
namespace JSP1038.Direct
open Matrix MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity (IsTate)
open LocalCorrespondence (IsLocalLanglandsData LF)
open Realization.Model FiniteTensor
open scoped TensorProduct
set_option maxHeartbeats 6800000
variable {K : Type} [Field K] [NumberField K]
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable (M : Realization.Model r π ψ) (L : Probe.Local M.infinity)

def bottomMap : W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] AutomorphicRepresentation.AdelicFunction K 2 :=
  M.realize.comp (TensorProduct.map L.globalMap LinearMap.id)

theorem bottom_inj : Function.Injective (bottomMap M L) :=
  M.injective.comp (Probe.map_inj _ _ L.global_inj Function.injective_id)

theorem bottom_range : LinearMap.range (bottomMap M L) ≤ π.V := by
  rw [← M.range]
  exact LinearMap.range_comp_le_range _ _

theorem bottom_twist (g : Gf K) (v : W K ⊗[ℂ] (M.fin : Type)) :
    bottomMap M L (M.bottomAction g v) =
      (∏ᶠ w, half w (atPlace w g)) • AutomorphicRepresentation.rt
        (AutomorphicRepresentation.finiteAdelicInclusion g) (bottomMap M L v) := by
  change M.realize (TensorProduct.map L.globalMap LinearMap.id
    (TensorProduct.map LinearMap.id (M.factors.twisted.action g) v)) = _
  exact (congrArg M.realize
    (interchange L.globalMap (M.factors.twisted.action g) v).symm).trans (M.twisted g _)

def Bottom (E : Curve K) : Prop :=
    ∃ a ε rec, IsLocalLanglandsData a ε rec ∧
      ∃ (ψ : AutomorphicRepresentation.Fam K 2) (D : MainClauses.ArithmeticGeometry.Field.Factors K)
        (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model rec π ψ)
        (L : Probe.Local M.infinity),
        AbelGeometry.IsEtaleModular ε rec (abelian E) 1 ψ D ∧ π.Cuspidal ∧ π.Rec rec ψ ∧ ArchType ψ ∧ Models M.c ∧
        FromSeries M L ∧ Function.Injective (bottomMap M L) ∧
        LinearMap.range (bottomMap M L) ≤ π.V ∧
        Function.Injective M.realize ∧ LinearMap.range M.realize = π.V ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ),
          IsTate (abelian E) ρ ∧ IsIrreducible (dual ρ) ∧
          ∀ ι : PadicAlgCl ℓ ≃+* ℂ, Model.Matching ι (dual ρ) ψ ∧
            Place.IsCompatible rec ι (dual ρ) ψ ∧
            ∀ v, (∃ V, Place.IsWeilDeligneAt (dual ρ) v V) ∧
              ∀ V, Place.IsWeilDeligneAt (dual ρ) v V →
                let σ := LocalParameter.halfTwist (M.c.fin v)
                ∃ B : GL (Fin 2) ℂ,
                  (rec _ 2 σ).N * B.val = B.val * V.N.map ι.toRingHom ∧
                  ∀ w, (rec _ 2 σ).ρ w * B.val =
                    B.val * (LF.nrm (1/2) w • (V.ρ w).map ι.toRingHom)

theorem bottom_of_corresponds (E : Curve K) (h : Corresponds E) : Bottom E := by
  obtain ⟨a,ε,rec,hrec,ψ,D,π,M,m,c,r,ht,hm,inj,ran,all⟩ := h
  obtain ⟨L,d,_⟩ := probe M hm
  exact ⟨a,ε,rec,hrec,ψ,D,π,M,L,m,c,r,ht,hm,d,bottom_inj M L,bottom_range M L,inj,ran,all⟩

theorem bottom_of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (E : Curve K) (he : integralEnd E) : Bottom E :=
  bottom_of_corresponds E (of_two modular compat E he)

end JSP1038.Direct
#print axioms JSP1038.Direct.bottom_twist
#print axioms JSP1038.Direct.bottom_of_two
end
end UnitBottomProduct

-- SliceEvaluation
section UnitSliceEvaluation

/-! The actual rationally equivariant function on the identity finite slice.
A comparison with forms need only recover this function. -/
noncomputable section
namespace JSP1038.Direct
open Realization.Model Adelic Adelic.Sections FiniteTensor
open scoped TensorProduct
set_option maxHeartbeats 6600000
variable {K : Type} [Field K] [NumberField K]
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable (M : Realization.Model r π ψ) (L : Probe.Local M.infinity)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def observe : W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] Slice K → ℂ where
  toFun v z := bottomMap M L v z.val
  map_add' := by intros; funext z; rw [map_add,Pi.add_apply,Pi.add_apply]
  map_smul' := by intros; funext z; rw [map_smul,Pi.smul_apply,Pi.smul_apply]; rfl

theorem covariance (γ : RationalGroup K) (v : W K ⊗[ℂ] (M.fin : Type)) :
    observe M L (M.bottomAction (JSP1038.diagonal γ).1 v) =
    sliceAction γ (observe M L v) := by
  funext z
  have aut := π.aut (bottomMap M L v) (bottom_range M L ⟨v,rfl⟩)
  change bottomMap M L (M.bottomAction (finiteDiag γ) v) z.val =
    scaleFinite (finiteDiag γ) * bottomMap M L v (adelicDiag γ⁻¹ * z.val * incl (finiteDiag γ))
  rw [bottom_twist,mul_assoc]
  exact congrArg (scaleFinite (finiteDiag γ) * ·)
    (aut.inv γ⁻¹ (z.val * incl (finiteDiag γ))).symm

theorem separates (v : W K ⊗[ℂ] (M.fin : Type))
    (h : ∀ g, observe M L (M.bottomAction g v) = 0) : v = 0 := by
  apply probe_zero L.globalMap L.global_inj v
  apply M.detect
  intro g z hz
  have e := congrFun (h g) (⟨z,hz⟩ : Slice K)
  exact (congrArg (fun t => M.realize t z)
    (interchange L.globalMap (M.factors.twisted.action g) v)).trans e

variable {A : ArchComplex K}
theorem cohomology (o : Origin A M.bottomAction (bottomDegree K))
    (read : (A.X (bottomDegree K) : Type) →ₗ[ℂ] Slice K → ℂ)
    (recover : read.comp o.ev = observe M L)
    (P : ∀ U, (actualTower (maximal K)).good U → Bounds U o) :
    Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds M.factors.twisted.action (totalAction K) := by
  apply of_bounds M.factors o _ P
  intro v hv
  apply separates M L v
  intro g
  rw [← recover,LinearMap.comp_apply]
  exact (congrArg read (hv g)).trans (map_zero _)

end JSP1038.Direct
#print axioms JSP1038.Direct.covariance
#print axioms JSP1038.Direct.separates
#print axioms JSP1038.Direct.cohomology
end
end UnitSliceEvaluation

-- FormCoordinates
section UnitFormCoordinates

/-! Construct the equivariant origin from a faithful list of scalar form
coefficients. Only membership of the computed functions in the image of
the coefficient map is required. -/
noncomputable section
namespace JSP1038.Direct
open Realization.Model Adelic Adelic.Sections FiniteTensor
open scoped TensorProduct
set_option maxHeartbeats 7600000
variable {K : Type} [Field K] [NumberField K]
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable (M : Realization.Model r π ψ) (L : Probe.Local M.infinity)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def coord (p : W K →ₗ[ℂ] M.arch) : W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] Slice K → ℂ where
  toFun v z := M.realize (TensorProduct.map p LinearMap.id v) z.val
  map_add' := by intros; funext z; rw [map_add,map_add,Pi.add_apply,Pi.add_apply]
  map_smul' := by intros; funext z; rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]; rfl

theorem coord_covariance (p : W K →ₗ[ℂ] M.arch)
    (γ : RationalGroup K) (v : W K ⊗[ℂ] (M.fin : Type)) :
    coord M p (M.bottomAction (JSP1038.diagonal γ).1 v) = sliceAction γ (coord M p v) := by
  let u := TensorProduct.map p (LinearMap.id : (M.fin : Type) →ₗ[ℂ] M.fin) v
  have aut := π.aut (M.realize u) (by rw [← M.range]; exact ⟨u,rfl⟩)
  have comm : M.realize (TensorProduct.map p LinearMap.id
      (M.bottomAction (finiteDiag γ) v)) =
      (∏ᶠ w, half w (atPlace w (finiteDiag γ))) •
        AutomorphicRepresentation.rt (incl (finiteDiag γ)) (M.realize u) :=
    (congrArg M.realize
      (interchange p (M.factors.twisted.action (finiteDiag γ)) v).symm).trans
        (M.twisted (finiteDiag γ) u)
  funext z
  change M.realize (TensorProduct.map p LinearMap.id
    (M.bottomAction (finiteDiag γ) v)) z.val =
    scaleFinite (finiteDiag γ) * M.realize u (adelicDiag γ⁻¹ * z.val * incl (finiteDiag γ))
  rw [comm,mul_assoc]
  exact congrArg (scaleFinite (finiteDiag γ) * ·)
    (aut.inv γ⁻¹ (z.val * incl (finiteDiag γ))).symm

variable {A : ArchComplex K}
structure FormCoordinates (A : ArchComplex K) where
  I : Type
  atProbe : I
  direction : I → W K →ₗ[ℂ] M.arch
  test : direction atProbe = L.globalMap
  value : (A.X (bottomDegree K) : Type) →ₗ[ℂ] I → Slice K → ℂ
  faithful : Function.Injective value
  left : ∀ γ y i, value ((A.X (bottomDegree K)).ρ γ y) i = sliceAction γ (value y i)
  exists_form : ∀ (w : W K) (x : M.fin),
    ∃ y, ∀ i, value y i = coord M (direction i) (w ⊗ₜ[ℂ] x)

namespace FormCoordinates
variable {M L} (C : FormCoordinates M L A)

theorem has_form (v : W K ⊗[ℂ] (M.fin : Type)) :
    ∃ y, ∀ i, C.value y i = coord M (C.direction i) v := by
  induction v using TensorProduct.inductionOn with
  | add _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u+v,fun i => by rw [map_add,Pi.add_apply,hu,hv,map_add]⟩
  | tmul w x => exact C.exists_form w x

def form (v : W K ⊗[ℂ] (M.fin : Type)) := (C.has_form v).choose
theorem values (v : W K ⊗[ℂ] (M.fin : Type)) (i : C.I) :
    C.value (C.form v) i = coord M (C.direction i) v := (C.has_form v).choose_spec i

def origin : Origin A M.bottomAction (bottomDegree K) where
  ev :=
    { toFun := C.form
      map_add' := by
        intro x y
        apply C.faithful
        funext i
        rw [map_add,Pi.add_apply,C.values,C.values,C.values,map_add]
      map_smul' := by
        intro a x
        apply C.faithful
        funext i
        rw [map_smul,Pi.smul_apply,C.values,C.values,map_smul]
        rfl }
  rational := by
    intro γ v
    apply C.faithful
    funext i
    change C.value (C.form (M.bottomAction (JSP1038.diagonal γ).1 v)) i =
      C.value ((A.X (bottomDegree K)).ρ γ (C.form v)) i
    rw [C.values,C.left,C.values,coord_covariance]

theorem embeds
    (P : ∀ U, (actualTower (maximal K)).good U → Bounds U C.origin) :
    Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds M.factors.twisted.action (totalAction K) := by
  let read := (LinearMap.proj C.atProbe).comp C.value
  apply cohomology M L C.origin read _ P
  apply LinearMap.ext
  intro v
  change C.value (C.form v) C.atProbe = observe M L v
  rw [C.values,C.test]
  rfl

end FormCoordinates
end JSP1038.Direct
#print axioms JSP1038.Direct.FormCoordinates.origin
#print axioms JSP1038.Direct.FormCoordinates.embeds
end
end UnitFormCoordinates

-- LocalDirections
section UnitLocalDirections

/-! Tangent coefficients in the same quotient spaces at every real and
complex place. The local maps do not depend on the other tensor factors. -/
noncomputable section
namespace JSP1038.Direct
open Matrix Tangent PiTensorProduct AutomorphicRepresentation Filter Realization.Model
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 7500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} (M : Realization.Model r π ψ)
variable (L : Probe.Local M.infinity)

structure RealDirections (w : Rv K) where
  eval : (Bool → ℂ) → (arch K).RW w →ₗ[ℂ] M.infinity (.inl w)
  test : eval (Pi.single false 1) = L.real w
  linear : ∀ x, IsLinearMap ℂ (fun v => eval v x)
  right : ∀ (y : ∀ p, M.c.V p), (∀ᶠ p in cofinite, y p = M.e p) →
    ∀ v x (k : SO), rt (realPlaceEmbedding₂ w (RealVector.asGL k))
      (insert M y (.inr (.inl w)) (eval v x)) =
        insert M y (.inr (.inl w)) (eval (symmetric k v) x)

structure ComplexDirections (w : Cv K) where
  eval : (Option Bool → ℂ) → (arch K).CW w →ₗ[ℂ] M.infinity (.inr w)
  test : eval (Pi.single (some false) 1) = L.complex w
  linear : ∀ x, IsLinearMap ℂ (fun v => eval v x)
  right : ∀ (y : ∀ p, M.c.V p), (∀ᶠ p in cofinite, y p = M.e p) →
    ∀ v x (k : SU), rt (complexPlaceAdelicEmbedding w (ComplexVector.asGL k))
      (insert M y (.inr (.inr w)) (eval v x)) =
        insert M y (.inr (.inr w)) (eval (adjoint k v) x)

theorem directions_real (d : FromSeries M L) (w : Rv K) : Nonempty (RealDirections M L w) := by
  obtain ⟨e,J,p,b,h⟩ := real_actions M L d w
  refine ⟨fun v => J.comp (RealVector.readAt (e 0) v),?_,?_,?_⟩
  · apply LinearMap.ext
    intro x
    exact (congrArg J (RealVector.direction_test _ x)).trans (b x)
  · intro x
    exact (J.comp (RealVector.direction (e 0) x)).isLinear
  · intro y hy v x k
    let u : UnitaryMatrices 2 ℝ :=
      ⟨RealVector.asGL k,(mem_specialUnitaryGroup_iff.mp k.property).1⟩
    have t : RealVector.direction (e 0) x v ∈ realSeries e := by
      rw [real_series_eq p]
      exact RealVector.direction_mem p x v
    exact (h y hy _ t (.inl u)).symm.trans (congrArg
      (fun f => insert M y (.inr (.inl w)) (J f)) (RealVector.direction_right _ _ _ k))

open ComplexVector in
theorem directions_complex (d : FromSeries M L) (w : Cv K) :
    Nonempty (ComplexDirections M L w) := by
  obtain ⟨l,J,p,b,h⟩ := complex_actions M L d w
  let B := (model l).comp traceless
  refine ⟨fun v => J.comp (line.toLinearMap.smulRight (B v)),?_,?_,?_⟩
  · apply LinearMap.ext
    intro x
    have e : B (Pi.single (some false) 1) = complexLowest l := by
      have u : traceless (Pi.single (some false) 1) = ComplexVector.top := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [traceless,ComplexVector.top]
      unfold B
      rw [LinearMap.comp_apply,u,model_top]
    exact (congrArg J (congrArg (line x • ·) e)).trans (b x)
  · intro x
    exact (J.comp (line x • B)).isLinear
  · intro y hy v x k
    let u : UnitaryMatrices 2 ℂ :=
      ⟨asGL k,(mem_specialUnitaryGroup_iff.mp k.property).1⟩
    have t : line x • B v ∈ complexSeries l := by
      have m := model_mem l p v
      unfold complexSeries at m ⊢
      rw [Series.complex_eq] at m ⊢
      exact (Series.moduleC l).smul_mem _ m
    have e : traceless (adjoint k v) = k.val * traceless v * star k.val := by
      apply reconstruct
      change (incl k * traceless v * incl k⁻¹).trace = 0
      rw [tr]
      simp [traceless,trace_fin_two]
    have s : rt (asGL k) (line x • B v) = line x • B (adjoint k v) := by
      change line x • rt (asGL k) (model l (traceless v)) = line x • model l (traceless (adjoint k v))
      rw [e]
      exact congrArg (line x • ·) (model_right l _ u)
    exact (h y hy _ t (.inl u)).symm.trans
      (congrArg (fun f => insert M y (.inr (.inr w)) (J f)) s)

end JSP1038.Direct
#print axioms JSP1038.Direct.directions_real
#print axioms JSP1038.Direct.directions_complex
end
end UnitLocalDirections

-- RealGlobalClosed
section UnitRealGlobalClosed

noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix Tangent PiTensorProduct AutomorphicRepresentation Filter Realization.Model
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 7600000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} {w : Rv K}
variable (d : FromSeries M L) (P : RealDirections M L w)
    (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p)
    (x : (arch K).RW w)

def matrix (i j : Bool) :=
  RamanujanSelberg.lie (realPlaceEmbedding₂ w) (axis i)
    (insert M y (.inr (.inl w)) (P.eval (Pi.single j 1) x))

include d hy
theorem equations :
    (∀ i j, matrix P y x i j = matrix P y x j i) ∧
    matrix P y x false false + matrix P y x true true = 0 := by
  obtain ⟨e,J,p,b,h⟩ := real_actions M L d w
  let F := (insertLinear M y (.inr (.inl w))).comp J
  let A := (insertLinear M y (.inr (.inl w))).comp (IsLinearMap.mk' _ (P.linear x))
  let B := F.comp (direction (e 0) x)
  have m (v : Bool → ℂ) : direction (e 0) x v ∈ realSeries e := by
    rw [real_series_eq p]
    exact direction_mem p x v
  let u : Bool → ℂ := Pi.single false 1
  have first : A u = B u := by
    change insert M y (.inr (.inl w)) (P.eval (Pi.single false 1) x) =
      insert M y (.inr (.inl w)) (J (direction (e 0) x (Pi.single false 1)))
    rw [P.test]
    exact congrArg (insert M y (.inr (.inl w))) (((congrArg J (direction_test (e 0) x)).trans (b x)).symm)
  have eAB : A = B := by
    apply real_axes A B first
    intro k
    let z : UnitaryMatrices 2 ℝ := ⟨asGL k,(mem_specialUnitaryGroup_iff.mp k.property).1⟩
    have a : A (symmetric k u) = rt (realPlaceEmbedding₂ w (asGL k)) (A u) :=
      (P.right y hy u x k).symm
    change A (symmetric k u) = B (symmetric k u)
    rw [a,first]
    exact (h y hy _ (m u) (.inl z)).symm.trans (congrArg F (direction_right _ _ _ k))
  have t (i j : Bool) : matrix P y x i j =
      F (RamanujanSelberg.lie (.id _) (axis i) (direction (e 0) x (Pi.single j 1))) := by
    change RamanujanSelberg.lie (realPlaceEmbedding₂ w) (axis i) (A (Pi.single j 1)) = _
    rw [eAB]
    exact (h y hy _ (m _) (.inr (axis i))).symm
  constructor
  · intro i j
    rw [t,t]
    exact congrArg F (closed (e 0) x i j)
  · rw [t,t,← map_add]
    exact (congrArg F (coclosed (e 0) x)).trans (map_zero F)

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.equations
end
end UnitRealGlobalClosed

-- ComplexEquations
section UnitComplexEquations

noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent RamanujanSelberg
set_option maxHeartbeats 5000000

theorem axis_trace (i : Fin 3) : (axis i).trace = 0 := by
  fin_cases i <;> simp [axis,cross,splitH,trace_fin_two]

theorem axis_entries (i : Fin 3) : traceless (entries (axis i)) = axis i :=
  reconstruct _ (axis_trace i)

def localD (l : Fin 2 → ℤ) (c : ℂ) (i j : Fin 3) :=
  lie (.id _) (axis i) (c • model l (axis j))

theorem local_val (l : Fin 2 → ℤ) (c : ℂ) (i j : Fin 3) (g : GL (Fin 2) ℂ) :
    localD l c i j g = c * (if l 0 = 1 then velocity i j g else -star (velocity i j g)) := by
  unfold localD model
  split
  · exact ((plus_jet i j g).const_mul c).deriv
  · exact ((minus_jet i j g).const_mul c).deriv

theorem closed (l : Fin 2 → ℤ) (c : ℂ) (i j : Fin 3) : localD l c i j = localD l c j i := by
  funext g
  rw [local_val,local_val,velocity_symm i j]

theorem coclosed (l : Fin 2 → ℤ) (c : ℂ) :
    localD l c 0 0 + localD l c 1 1 + localD l c 2 2 = 0 := by
  funext g
  simp only [Pi.add_apply,Pi.zero_apply,local_val,← mul_add]
  split
  · rw [velocity_trace,mul_zero]
  · rw [← neg_add,← neg_add,← star_add,← star_add,velocity_trace,star_zero,neg_zero,mul_zero]

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.closed
#print axioms JSP1038.Direct.ComplexVector.coclosed
end
end UnitComplexEquations

-- FullUnitary
section UnitFullUnitary

/-! The SU(2) test identities force the entire U(2) action on the
same chosen coefficients, including the central circle. -/
noncomputable section
namespace JSP1038.Direct.ComplexVector
open Tangent Matrix AutomorphicRepresentation Filter
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical
set_option maxHeartbeats 6700000

def conjugate (k : UnitaryMatrices 2 ℂ) (v : Option Bool → ℂ) :=
  entries (k.val.val * traceless v * star k.val.val)

theorem conjugate_eq (k : UnitaryMatrices 2 ℂ) (v : Option Bool → ℂ) :
    traceless (conjugate k v) = k.val.val * traceless v * star k.val.val := by
  apply reconstruct
  rw [trace_mul_cycle,mem_unitaryGroup_iff'.mp k.property,one_mul]
  simp [traceless,trace_fin_two]

def base : Option Bool → ℂ := Pi.single (some false) 1
theorem base_eq : traceless base = top := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [base,traceless,top]

variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} {w : Cv K}

theorem unitary_right (d : FromSeries M L) (P : ComplexDirections M L w)
    (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p)
    (v : Option Bool → ℂ) (x : (arch K).CW w) (k : UnitaryMatrices 2 ℂ) :
    rt (complexPlaceAdelicEmbedding w k.val) (insert M y (.inr (.inr w)) (P.eval v x)) =
      insert M y (.inr (.inr w)) (P.eval (conjugate k v) x) := by
  obtain ⟨F,b,_,u⟩ := global_directions M L d w y hy
  let A := (insertLinear M y (.inr (.inr w))).comp
    ((IsLinearMap.mk' _ (P.linear x)).comp entries)
  let B := line x • F
  have first_eq : A top = B top := by
    have e : entries top = base := by rw [← base_eq,entries_left]
    change insert M y (.inr (.inr w)) (P.eval (entries top) x) = line x • F top
    rw [e,base,P.test,← map_smul]
    exact (b x).symm
  have orbit (g : SU) : A (g.val * top * star g.val) = B (g.val * top * star g.val) := by
    let k' : UnitaryMatrices 2 ℂ := ⟨asGL g,(mem_specialUnitaryGroup_iff.mp g.property).1⟩
    have left : rt (complexPlaceAdelicEmbedding w (asGL g)) (A top) =
        A (g.val * top * star g.val) := by
      rw [← base_eq]
      change rt _ (insert M y (.inr (.inr w)) (P.eval (entries (traceless base)) x)) = _
      rw [entries_left]
      exact P.right y hy base x g
    rw [← left,first_eq,← base_eq]
    exact congrArg (line x • ·) (u base k')
  have eq (t : Option Bool → ℂ) : A (traceless t) = B (traceless t) := by
    rw [directions]
    simp only [map_add,map_smul,first_eq,orbit]
  have val (t : Option Bool → ℂ) :
      insert M y (.inr (.inr w)) (P.eval t x) = line x • F (traceless t) := by
    have e := eq t
    change insert M y (.inr (.inr w)) (P.eval (entries (traceless t)) x) = _ at e
    rwa [entries_left] at e
  rw [val,val,conjugate_eq]
  exact congrArg (line x • ·) (u v k)

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.conjugate_eq
#print axioms JSP1038.Direct.ComplexVector.unitary_right
end
end UnitFullUnitary

-- ComplexGlobalClosed
section UnitComplexGlobalClosed

noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent PiTensorProduct AutomorphicRepresentation Filter Realization.Model
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 6900000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} {w : Cv K}
variable (d : FromSeries M L) (P : ComplexDirections M L w)
    (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p)
    (x : (arch K).CW w)

def matrix (i j : Fin 3) :=
  RamanujanSelberg.lie (complexPlaceAdelicEmbedding w) (axis i)
    (insert M y (.inr (.inr w)) (P.eval (entries (axis j)) x))

include d hy
theorem equations :
    (∀ i j, matrix P y x i j = matrix P y x j i) ∧
    matrix P y x 0 0 + matrix P y x 1 1 + matrix P y x 2 2 = 0 := by
  obtain ⟨l,J,p,b,h⟩ := complex_actions M L d w
  let F := (insertLinear M y (.inr (.inr w))).comp J
  let A := (insertLinear M y (.inr (.inr w))).comp (IsLinearMap.mk' _ (P.linear x))
  let C := line x • ((model l).comp traceless)
  let B := F.comp C
  have m (v : Option Bool → ℂ) : C v ∈ complexSeries l := by
    have z := model_mem l p v
    unfold complexSeries at z ⊢
    rw [Series.complex_eq] at z ⊢
    exact (Series.moduleC l).smul_mem _ z
  have first : A base = B base := by
    have t : C base = complexLift l x := by
      rw [show C = line x • ((model l).comp traceless) from rfl,LinearMap.smul_apply,
        LinearMap.comp_apply,base_eq,model_top]
      rfl
    change insert M y (.inr (.inr w)) (P.eval (Pi.single (some false) 1) x) =
      insert M y (.inr (.inr w)) (J (C base))
    rw [P.test,t]
    exact congrArg (insert M y (.inr (.inr w))) (b x).symm
  have eAB : A = B := by
    apply complex_axes A B first
    intro k
    let z : UnitaryMatrices 2 ℂ := ⟨asGL k,(mem_specialUnitaryGroup_iff.mp k.property).1⟩
    have a : A (adjoint k base) = rt (complexPlaceAdelicEmbedding w (asGL k)) (A base) :=
      (P.right y hy base x k).symm
    change A (adjoint k base) = B (adjoint k base)
    rw [a,first]
    refine (h y hy _ (m base) (.inl z)).symm.trans (congrArg F ?_)
    change rt (asGL k) (line x • model l (traceless base)) = line x • model l (traceless (adjoint k base))
    have r : traceless (adjoint k base) = k.val * traceless base * star k.val := by
      apply reconstruct
      change (incl k * traceless base * incl k⁻¹).trace = 0
      rw [tr]
      simp [traceless,trace_fin_two]
    rw [r]
    exact congrArg (line x • ·) (model_right l (traceless base) z)
  have t (i j : Fin 3) : matrix P y x i j = F (localD l (line x) i j) := by
    change RamanujanSelberg.lie (complexPlaceAdelicEmbedding w) (axis i) (A (entries (axis j))) = _
    rw [eAB]
    refine (h y hy _ (m (entries (axis j))) (.inr (axis i))).symm.trans (congrArg F ?_)
    have q : C (entries (axis j)) = line x • model l (axis j) :=
      congrArg (fun z => line x • model l z) (axis_entries j)
    rw [q]
    rfl
  constructor
  · intro i j
    rw [t,t]
    exact congrArg F (closed l (line x) i j)
  · rw [t,t,t,← map_add,← map_add]
    exact (congrArg F (coclosed l (line x))).trans (map_zero F)

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.equations
end
end UnitComplexGlobalClosed

-- Directions
section UnitDirections

/-! Assemble all tangent directions in the same product. The normalized
coefficients are smooth, transform by ordinary left pullback and separate
the tensor after finite translations. -/
noncomputable section
namespace JSP1038.Direct
open Tangent Realization.Model Adelic Adelic.Sections FiniteTensor
open scoped Classical TensorProduct
set_option maxHeartbeats 7300000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : AutomorphicRepresentation.Rep K 2} {ψ : AutomorphicRepresentation.Fam K 2}
variable (M : Realization.Model r π ψ) (L : Probe.Local M.infinity)

structure Directions where
  real : ∀ w, RealDirections M L w
  complex : ∀ w, ComplexDirections M L w

theorem directions (d : FromSeries M L) : Nonempty (Directions M L) :=
  ⟨⟨fun w => Classical.choice (directions_real M L d w),
    fun w => Classical.choice (directions_complex M L d w)⟩⟩

abbrev Axes (K : Type) [Field K] [NumberField K] :=
  (Rv K → Bool → ℂ) × (Cv K → Option Bool → ℂ)
def standard : Axes K := (fun _ => Pi.single false 1,fun _ => Pi.single (some false) 1)

namespace Directions
variable {M L} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def atAxes (a : Axes K) : W K →ₗ[ℂ] M.arch :=
  (Split.combine M.infinity).comp (TensorProduct.map
    (PiTensorProduct.map fun w => (D.complex w).eval (a.2 w))
    (PiTensorProduct.map fun w => (D.real w).eval (a.1 w)) ∘ₗ
    (TensorProduct.comm ℂ _ _).toLinearMap)

theorem probe_eq : D.atAxes standard = L.globalMap := by
  simp only [atAxes,standard,ComplexDirections.test,RealDirections.test]
  rfl

def scalar (a : Axes K) : W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] Gi K → ℂ :=
  Realization.Model.normalize.comp (coord M (D.atAxes a))

theorem smooth (a : Axes K) (v : W K ⊗[ℂ] (M.fin : Type)) :
    SmoothScalar (D.scalar a v) :=
  M.smooth_tensor (TensorProduct.map (D.atAxes a) LinearMap.id v)

theorem pull (a : Axes K) (γ : RationalGroup K) (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a (M.bottomAction (JSP1038.diagonal γ).1 v) x =
      D.scalar a v ((JSP1038.diagonal γ⁻¹).2 * x) := by
  unfold scalar
  rw [LinearMap.comp_apply,coord_covariance,normalize_action]
  rfl

theorem separates_all (v : W K ⊗[ℂ] (M.fin : Type))
    (h : ∀ g, D.scalar standard (M.bottomAction g v) = 0) : v = 0 := by
  apply separates M L v
  intro g
  have e := h g
  rw [scalar,LinearMap.comp_apply,D.probe_eq] at e
  exact normalize_inj (e.trans (map_zero _).symm)

end Directions
end JSP1038.Direct
#print axioms JSP1038.Direct.directions
#print axioms JSP1038.Direct.Directions.smooth
#print axioms JSP1038.Direct.Directions.pull
#print axioms JSP1038.Direct.Directions.separates_all
end
end UnitDirections

-- DirectionProduct
section UnitDirectionProduct

/-! Reduce the full compact covariance to a single updated factor of a
pure tensor. The finite part ranges over the restricted product. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model PiTensorProduct AutomorphicRepresentation Filter Tangent
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 1700000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

abbrev RR (K : Type) [Field K] [NumberField K] := ∀ i : Rv K, (arch K).RW i
abbrev CC (K : Type) [Field K] [NumberField K] := ∀ i : Cv K, (arch K).CW i
def vector (b : RR K) (c : CC K) : W K :=
  tprod ℂ b ⊗ₜ[ℂ] tprod ℂ c

def product (a : Axes K) (b : RR K) (c : CC K) : ∀ w, M.infinity w :=
  Split.pair M.infinity (fun i => (D.real i).eval (a.1 i) (b i))
    (fun i => (D.complex i).eval (a.2 i) (c i))

theorem vector_product (a : Axes K) (b : RR K) (c : CC K) :
    D.atAxes a (vector b c) = tprod ℂ (D.product a b c) := by
  unfold atAxes vector product
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.comm_tmul,
       TensorProduct.map_tmul,PiTensorProduct.map_tprod,PiTensorProduct.map_tprod,Split.combine_pure]

def output (a : Axes K) :
    W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] AdelicFunction K 2 :=
  M.realize.comp (TensorProduct.map (D.atAxes a) LinearMap.id)

theorem pure (a : Axes K) (b : RR K) (c : CC K)
    (x : ∀ i, Split.L M.fiber i) (hx : ∀ᶠ i in cofinite, x i = Split.fst M.fiber M.e i) :
    let v : M.fin := ⟨tprod ℂ x,Submodule.subset_span ⟨x,hx,rfl⟩⟩
    D.output a (vector b c ⊗ₜ[ℂ] v) =
      M.T (tprod ℂ (Split.pair M.fiber x (D.product a b c))) := by
  intro v
  unfold output
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,D.vector_product,LinearMap.id_apply]
  change M.T (Split.join M.fiber M.e _ ) = _
  erw [Split.join_apply]
  exact congrArg M.T (Split.combine_pure M.fiber x (D.product a b c))

theorem vectors_ext {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (f g : W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] Z)
    (h : ∀ (b : RR K) (c : CC K) (x : ∀ i, Split.L M.fiber i)
      (hx : ∀ᶠ i in cofinite, x i = Split.fst M.fiber M.e i),
      let v : M.fin := ⟨tprod ℂ x,Submodule.subset_span ⟨x,hx,rfl⟩⟩
      f (vector b c ⊗ₜ[ℂ] v) = g (vector b c ⊗ₜ[ℂ] v)) : f = g := by
  apply TensorProduct.ext'
  intro w v
  induction w using TensorProduct.inductionOn with
  | add _ _ a b => rw [TensorProduct.add_tmul,map_add,map_add,a,b]
  | tmul b c =>
    induction b using PiTensorProduct.induction_on with
    | add x y a b => simp only [TensorProduct.add_tmul,map_add,a,b]
    | smul_tprod r b =>
      rw [← TensorProduct.smul_tmul',← TensorProduct.smul_tmul',map_smul,map_smul]
      congr 1
      induction c using PiTensorProduct.induction_on with
      | add x y a b => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,a,b]
      | smul_tprod s c =>
        rw [TensorProduct.tmul_smul,← TensorProduct.smul_tmul',map_smul,map_smul]
        congr 1
        obtain ⟨x,hx⟩ := v
        induction hx using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨z,hz,rfl⟩ := ht
          exact h b c z hz
        | zero =>
          change f (vector b c ⊗ₜ[ℂ] (0 : M.fin)) = g (vector b c ⊗ₜ[ℂ] (0 : M.fin))
          rw [TensorProduct.tmul_zero,map_zero,map_zero]
        | add x z hx hz a d =>
          let u : M.fin := ⟨x,hx⟩
          let v : M.fin := ⟨z,hz⟩
          change f (vector b c ⊗ₜ[ℂ] (u+v)) = g (vector b c ⊗ₜ[ℂ] (u+v))
          rw [TensorProduct.tmul_add,map_add,map_add]
          exact congrArg₂ (· + ·) a d
        | smul r x hx a =>
          let u : M.fin := ⟨x,hx⟩
          change f (vector b c ⊗ₜ[ℂ] (r • u)) = g (vector b c ⊗ₜ[ℂ] (r • u))
          rw [TensorProduct.tmul_smul,map_smul,map_smul]
          exact congrArg (r • ·) a

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.pure
#print axioms JSP1038.Direct.Directions.vectors_ext
end
end UnitDirectionProduct

-- CompactOutput
section UnitCompactOutput

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model PiTensorProduct AutomorphicRepresentation Filter Tangent
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 8100000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def translateBy (g : GA K) : Module.End ℂ (AdelicFunction K 2) where
  toFun := rt g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shiftR (a : Axes K) (w : Rv K) (t : Bool → ℂ) : Axes K := (Function.update a.1 w t,a.2)
def shiftC (a : Axes K) (w : Cv K) (t : Option Bool → ℂ) : Axes K := (a.1,Function.update a.2 w t)

theorem replaceR (a : Axes K) (w : Rv K) (t : Bool → ℂ) (b : RR K) (c : CC K) :
    D.product (shiftR a w t) b c =
      Function.update (D.product a b c) (.inl w) ((D.real w).eval t (b w)) := by
  funext p
  cases p with
  | inr i => simp [product,shiftR,Split.pair]
  | inl i =>
    by_cases h : i = w
    · subst i; simp [product,shiftR,Split.pair]
    · simp [product,shiftR,Split.pair,h]

theorem replaceC (a : Axes K) (w : Cv K) (t : Option Bool → ℂ) (b : RR K) (c : CC K) :
    D.product (shiftC a w t) b c =
      Function.update (D.product a b c) (.inr w) ((D.complex w).eval t (c w)) := by
  funext p
  cases p with
  | inl i => simp [product,shiftC,Split.pair]
  | inr i =>
    by_cases h : i = w
    · subst i; simp [product,shiftC,Split.pair]
    · simp [product,shiftC,Split.pair,h]

theorem real_action (a : Axes K) (w : Rv K) (k : SO) :
    (translateBy (realPlaceEmbedding₂ w (RealVector.asGL k))).comp (D.output a) =
      D.output (shiftR a w (symmetric k (a.1 w))) := by
  apply vectors_ext
  intro b c x hx u
  let y := Split.pair M.fiber x (D.product a b c)
  have h := (D.real w).right y (Split.tail M.fiber M.e x _ hx) (a.1 w) (b w) k
  have e : insert M y (.inr (.inl w)) ((D.real w).eval (a.1 w) (b w)) = M.T (tprod ℂ y) := by
    change M.T (tprod ℂ (Function.update y (.inr (.inl w)) (y (.inr (.inl w))))) = _
    rw [Function.update_eq_self]
  rw [e] at h
  rw [LinearMap.comp_apply,D.pure _ _ _ x hx,D.pure _ _ _ x hx,D.replaceR,Split.right]
  exact h

theorem complex_action (d : FromSeries M L) (a : Axes K) (w : Cv K)
    (k : UnitaryMatrices 2 ℂ) :
    (translateBy (complexPlaceAdelicEmbedding w k.val)).comp (D.output a) =
      D.output (shiftC a w (ComplexVector.conjugate k (a.2 w))) := by
  apply vectors_ext
  intro b c x hx u
  let y := Split.pair M.fiber x (D.product a b c)
  have h := ComplexVector.unitary_right d (D.complex w) y
    (Split.tail M.fiber M.e x _ hx) (a.2 w) (c w) k
  have e : insert M y (.inr (.inr w)) ((D.complex w).eval (a.2 w) (c w)) = M.T (tprod ℂ y) := by
    change M.T (tprod ℂ (Function.update y (.inr (.inr w)) (y (.inr (.inr w))))) = _
    rw [Function.update_eq_self]
  rw [e] at h
  rw [LinearMap.comp_apply,D.pure _ _ _ x hx,D.pure _ _ _ x hx,D.replaceC,Split.right]
  exact h

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.real_action
#print axioms JSP1038.Direct.Directions.complex_action
end
end UnitCompactOutput

-- OutputDerivative
section UnitOutputDerivative

noncomputable section
namespace JSP1038.Direct.Directions
open Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem output_aut (a : Axes K) (v : W K ⊗[ℂ] (M.fin : Type)) : IsAut (D.output a v) := by
  apply π.aut
  rw [← M.range]
  exact ⟨_,rfl⟩

def diffAlong (a : Axes K) (u : ℝ → GA K)
    (s : ∀ φ : AdelicFunction K 2, IsAut φ → ∀ g, Differentiable ℝ (fun t => φ (g*u t))) :
    W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] AdelicFunction K 2 where
  toFun v g := deriv (fun t => D.output a v (g*u t)) 0
  map_add' v z := by
    funext g
    rw [map_add]
    exact ((s _ (D.output_aut a v) g 0).hasDerivAt.add
      (s _ (D.output_aut a z) g 0).hasDerivAt).deriv
  map_smul' c v := by
    funext g
    rw [map_smul]
    exact ((s _ (D.output_aut a v) g 0).hasDerivAt.const_mul c).deriv

def dr (a : Axes K) (w : Rv K) (i : Bool) :=
  D.diffAlong a (fun t => realPlaceEmbedding₂ w (RealVector.path (RealVector.axis i) t))
    (by
      intro φ p g
      have h := along_real p g w i
      simp only [coordR,single_value] at h
      exact h)

def dc (a : Axes K) (w : Cv K) (i : Fin 3) :=
  D.diffAlong a (fun t => complexPlaceAdelicEmbedding w (ComplexVector.path i t))
    (by
      intro φ p g
      have h := along_complex p g w i
      simp only [coordC,single_value] at h
      exact h)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.dr
#print axioms JSP1038.Direct.Directions.dc
end
end UnitOutputDerivative

-- DerivativeEquations
section UnitDerivativeEquations

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def derivR (a : Axes K) (w : Rv K) (i j : Bool) :=
  D.dr (shiftR a w (Pi.single j 1)) w i

theorem evalR (a : Axes K) (w : Rv K) (i j : Bool) (b : RR K) (c : CC K)
    (z : ∀ p, Split.L M.fiber p) (hz : ∀ᶠ p in cofinite, z p = Split.fst M.fiber M.e p) :
    let t : M.fin := ⟨tprod ℂ z,Submodule.subset_span ⟨z,hz,rfl⟩⟩
    D.derivR a w i j (vector b c ⊗ₜ[ℂ] t) =
      RealVector.matrix (D.real w) (Split.pair M.fiber z (D.product a b c)) (b w) i j := by
  intro t
  change RamanujanSelberg.lie (realPlaceEmbedding₂ w) (RealVector.axis i)
    (D.output (shiftR a w (Pi.single j 1)) (vector b c ⊗ₜ[ℂ] t)) = _
  rw [D.pure _ _ _ z hz,D.replaceR,Split.right]
  rfl

theorem equationsR (d : FromSeries M L) (a : Axes K) (w : Rv K) :
    (∀ i j, D.derivR a w i j = D.derivR a w j i) ∧
    D.derivR a w false false + D.derivR a w true true = 0 := by
  constructor
  · intro i j
    apply vectors_ext
    intro b c z hz t
    rw [D.evalR _ _ _ _ _ _ z hz,D.evalR _ _ _ _ _ _ z hz]
    exact (RealVector.equations d (D.real w) _ (Split.tail M.fiber M.e z _ hz) (b w)).1 i j
  · apply vectors_ext
    intro b c z hz t
    simp only [LinearMap.add_apply,LinearMap.zero_apply]
    rw [D.evalR _ _ _ _ _ _ z hz,D.evalR _ _ _ _ _ _ z hz]
    exact (RealVector.equations d (D.real w) _ (Split.tail M.fiber M.e z _ hz) (b w)).2

def derivC (a : Axes K) (w : Cv K) (i j : Fin 3) :=
  D.dc (shiftC a w (Tangent.entries (ComplexVector.axis j))) w i

theorem evalC (a : Axes K) (w : Cv K) (i j : Fin 3) (b : RR K) (c : CC K)
    (z : ∀ p, Split.L M.fiber p) (hz : ∀ᶠ p in cofinite, z p = Split.fst M.fiber M.e p) :
    let t : M.fin := ⟨tprod ℂ z,Submodule.subset_span ⟨z,hz,rfl⟩⟩
    D.derivC a w i j (vector b c ⊗ₜ[ℂ] t) =
      ComplexVector.matrix (D.complex w) (Split.pair M.fiber z (D.product a b c)) (c w) i j := by
  intro t
  change RamanujanSelberg.lie (complexPlaceAdelicEmbedding w) (ComplexVector.axis i)
    (D.output (shiftC a w (Tangent.entries (ComplexVector.axis j))) (vector b c ⊗ₜ[ℂ] t)) = _
  rw [D.pure _ _ _ z hz,D.replaceC,Split.right]
  rfl

theorem equationsC (d : FromSeries M L) (a : Axes K) (w : Cv K) :
    (∀ i j, D.derivC a w i j = D.derivC a w j i) ∧
    D.derivC a w 0 0 + D.derivC a w 1 1 + D.derivC a w 2 2 = 0 := by
  constructor
  · intro i j
    apply vectors_ext
    intro b c z hz t
    rw [D.evalC _ _ _ _ _ _ z hz,D.evalC _ _ _ _ _ _ z hz]
    exact (ComplexVector.equations d (D.complex w) _ (Split.tail M.fiber M.e z _ hz) (c w)).1 i j
  · apply vectors_ext
    intro b c z hz t
    simp only [LinearMap.add_apply,LinearMap.zero_apply]
    rw [D.evalC _ _ _ _ _ _ z hz,D.evalC _ _ _ _ _ _ z hz,D.evalC _ _ _ _ _ _ z hz]
    exact (ComplexVector.equations d (D.complex w) _ (Split.tail M.fiber M.e z _ hz) (c w)).2

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.equationsR
#print axioms JSP1038.Direct.Directions.equationsC
end
end UnitDerivativeEquations

-- ScalarCompact
section UnitScalarCompact

/-! Normalized coordinate covariance on the product of completions. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model PiTensorProduct AutomorphicRepresentation Filter Tangent Matrix
open NumberField NumberField.InfinitePlace.Completion RamanujanSelberg
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5700000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem scalar_at (a : Axes K) (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a v x = scaleArch x * D.output a v (toSlice x).val := rfl

theorem scalar_action {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace K)
    (e : w.Completion ≃+* 𝕜) (he : Isometry e) (k : UnitaryMatrices 2 𝕜)
    (a b : Axes K)
    (act : (translateBy (infinitePlaceEmbedding w e k.val)).comp (D.output a) = D.output b)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a v (x * singlePlace w e k.val) = D.scalar b v x := by
  rw [scalar_at,scalar_at,map_mul scaleArch,compact_weight w e k.val he k.property,
    mul_one,slice_single,← act]
  rfl

theorem scalar_real (a : Axes K) (w : Rv K) (k : SO)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a v (x * singlePlace w.val (ringEquivRealOfIsReal w.property) (RealVector.asGL k)) =
    D.scalar (shiftR a w (symmetric k (a.1 w))) v x :=
  D.scalar_action _ _ (isometry_extensionEmbeddingOfIsReal w.property)
    ⟨RealVector.asGL k,(mem_specialUnitaryGroup_iff.mp k.property).1⟩ _ _ (D.real_action a w k) v x

theorem scalar_complex (d : FromSeries M L) (a : Axes K) (w : Cv K)
    (k : UnitaryMatrices 2 ℂ) (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a v (x * singlePlace w.val (ringEquivComplexOfIsComplex w.property) k.val) =
    D.scalar (shiftC a w (ComplexVector.conjugate k (a.2 w))) v x :=
  D.scalar_action _ _ (isometry_extensionEmbedding w.val)
    k _ _ (D.complex_action d a w k) v x

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.scalar_real
#print axioms JSP1038.Direct.Directions.scalar_complex
end
end UnitScalarCompact

-- ScalarJet
section UnitScalarJet

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem scalar_jetR (a : Axes K) (w : Rv K) (i : Bool)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    HasDerivAt (fun t => D.scalar a v (x * coordR w i t))
      (scaleArch x * D.dr a w i v (toSlice x).val) 0 := by
  simp only [scalar_at,map_mul scaleArch,coordR_weight,mul_one,slice_product]
  have h := (along_real (D.output_aut a v) (toSlice x).val w i 0).hasDerivAt
  simp only [coordR,single_value] at h ⊢
  exact h.const_mul _

theorem scalar_jetC (a : Axes K) (w : Cv K) (i : Fin 3)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    HasDerivAt (fun t => D.scalar a v (x * coordC w i t))
      (scaleArch x * D.dc a w i v (toSlice x).val) 0 := by
  simp only [scalar_at,map_mul scaleArch,coordC_weight,mul_one,slice_product]
  have h := (along_complex (D.output_aut a v) (toSlice x).val w i 0).hasDerivAt
  simp only [coordC,single_value] at h ⊢
  exact h.const_mul _

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.scalar_jetR
#print axioms JSP1038.Direct.Directions.scalar_jetC
end
end UnitScalarJet

-- TangentCoefficients
section UnitTangentCoefficients

/-! Linearization in all tangent slots, with one slot at each place.
This is the mixed component of the differential form on the group. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Realization.Model Adelic Adelic.Sections
open scoped Classical TensorProduct
set_option maxHeartbeats 7800000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : AutomorphicRepresentation.Rep K 2} {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

abbrev Slots (K : Type) [Field K] [NumberField K] :=
  (⨂[ℂ] _w : Cv K, Option Bool → ℂ) ⊗[ℂ] (⨂[ℂ] _w : Rv K, Bool → ℂ)
def tuple (a : Axes K) : Slots K :=
  PiTensorProduct.tprod ℂ a.2 ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ a.1

def atReal (w : Rv K) : (Bool → ℂ) →ₗ[ℂ] (arch K).RW w →ₗ[ℂ] M.infinity (.inl w) where
  toFun := (D.real w).eval
  map_add' u v := LinearMap.ext fun x => ((D.real w).linear x).map_add u v
  map_smul' c v := LinearMap.ext fun x => ((D.real w).linear x).map_smul c v

def atComplex (w : Cv K) :
    (Option Bool → ℂ) →ₗ[ℂ] (arch K).CW w →ₗ[ℂ] M.infinity (.inr w) where
  toFun := (D.complex w).eval
  map_add' u v := LinearMap.ext fun x => ((D.complex w).linear x).map_add u v
  map_smul' c v := LinearMap.ext fun x => ((D.complex w).linear x).map_smul c v

def along : Slots K →ₗ[ℂ] W K →ₗ[ℂ] M.arch :=
  let s := TensorProduct.map₂ (PiTensorProduct.map₂ D.atComplex) (PiTensorProduct.map₂ D.atReal)
  { toFun t := (Split.combine M.infinity).comp
      ((s t).comp (TensorProduct.comm ℂ _ _).toLinearMap)
    map_add' x y := by
      apply LinearMap.ext
      intro z
      simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
    map_smul' c x := by
      apply LinearMap.ext
      intro z
      simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply] }

theorem map_tuple {I : Type} {X Y Z : I → Type}
    [∀ i, AddCommMonoid (X i)] [∀ i, AddCommMonoid (Y i)] [∀ i, AddCommMonoid (Z i)]
    [∀ i, Module ℂ (X i)] [∀ i, Module ℂ (Y i)] [∀ i, Module ℂ (Z i)]
    (p : ∀ i, X i →ₗ[ℂ] Y i →ₗ[ℂ] Z i) (x : ∀ i, X i) :
    PiTensorProduct.map₂ p (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.map (fun i => p i (x i)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  exact (PiTensorProduct.map₂_tprod_tprod p x y).trans (PiTensorProduct.map_tprod _ _).symm

theorem along_tuple (a : Axes K) : D.along (tuple a) = D.atAxes a := by
  change (Split.combine M.infinity).comp
    ((TensorProduct.map₂ (PiTensorProduct.map₂ D.atComplex) (PiTensorProduct.map₂ D.atReal)
      (tuple a)).comp (TensorProduct.comm ℂ _ _).toLinearMap) = _
  rw [tuple,TensorProduct.map₂_apply_tmul,map_tuple,map_tuple]
  rfl

def coefficient (v : W K ⊗[ℂ] (M.fin : Type)) : Slots K →ₗ[ℂ] Gi K → ℂ where
  toFun t := Realization.Model.normalize (coord M (D.along t) v)
  map_add' s t := by
    rw [map_add D.along,← map_add Realization.Model.normalize]
    apply congrArg
    funext z
    simp only [coord, LinearMap.coe_mk, AddHom.coe_mk,TensorProduct.map_add_left,
      LinearMap.add_apply,map_add,Pi.add_apply]
  map_smul' c t := by
    rw [map_smul D.along,RingHom.id_apply,← map_smul Realization.Model.normalize]
    apply congrArg
    funext z
    simp only [coord, LinearMap.coe_mk, AddHom.coe_mk,TensorProduct.map_smul_left,
      LinearMap.smul_apply,map_smul,Pi.smul_apply]

theorem on_tuple (v : W K ⊗[ℂ] (M.fin : Type)) (a : Axes K) :
    D.coefficient v (tuple a) = D.scalar a v := by
  change Realization.Model.normalize (coord M (D.along (tuple a)) v) = _
  rw [along_tuple]
  rfl

theorem smooth_all (v : W K ⊗[ℂ] (M.fin : Type)) (t : Slots K) :
    SmoothScalar (D.coefficient v t) :=
  M.smooth_tensor (TensorProduct.map (D.along t) LinearMap.id v)

theorem pull_all (γ : RationalGroup K) (v : W K ⊗[ℂ] (M.fin : Type)) (t : Slots K) (x : Gi K) :
    D.coefficient (M.bottomAction (JSP1038.diagonal γ).1 v) t x =
      D.coefficient v t ((JSP1038.diagonal γ⁻¹).2 * x) := by
  change Realization.Model.normalize (coord M (D.along t)
    (M.bottomAction (JSP1038.diagonal γ).1 v)) x = _
  rw [coord_covariance,normalize_action]
  rfl

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.on_tuple
#print axioms JSP1038.Direct.Directions.smooth_all
#print axioms JSP1038.Direct.Directions.pull_all
end
end UnitTangentCoefficients

-- AlternatingCoefficients
section UnitAlternatingCoefficients

/-! Alternation with one argument from each archimedean tangent space.
Use the split central directions as extra variables and kill them by
projection. No orientation or factorial division is required. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Realization.Model Adelic Adelic.Sections NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 7200000
variable {K : Type} [Field K] [NumberField K]

abbrev Index (K : Type) [Field K] [NumberField K] := Rv K ⊕ Cv K

theorem degree : Fintype.card (Index K) = bottomDegree K := by
  rw [Fintype.card_sum]
  unfold bottomDegree InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces
  congr 2 <;> apply Subsingleton.elim

def Labels : Index K → Type
  | .inl _ => Bool
  | .inr _ => Option Bool

abbrev Part (i : Index K) := Labels i → ℂ
abbrev Space (K : Type) [Field K] [NumberField K] :=
  (Index K → ℂ) × (∀ i : Index K, Part i)

local instance : AddCommGroup (Slots K) := Module.addCommMonoidToAddCommGroup ℂ

def ordered : MultilinearMap ℂ (fun _ : Index K => Space K) (Slots K) :=
  (Split.separate (Part (K := K))).compMultilinearMap
    ((PiTensorProduct.tprod ℂ).compLinearMap
      (fun i => (LinearMap.proj i).comp (LinearMap.snd ℂ _ _)))

def exterior : (Space K) [⋀^Index K]→ₗ[ℂ] Slots K :=
  MultilinearMap.alternatization ordered

def block (a : Axes K) (i : Index K) : Space K :=
  (0,Pi.single i (Split.pair (Part (K := K)) a.1 a.2 i))

theorem ordered_block (a : Axes K) : ordered (block a) = tuple a := by
  change Split.separate (Part (K := K))
    (PiTensorProduct.tprod ℂ (fun i => (block a i).2 i)) = _
  have h : (fun i => (block a i).2 i) = Split.pair (Part (K := K)) a.1 a.2 :=
    funext fun i => Pi.single_eq_same _ _
  rw [h]
  exact (congrArg (Split.separate (Part (K := K))) (Split.combine_pure
    (Part (K := K)) a.1 a.2).symm).trans
    (LinearMap.congr_fun (Split.recover (Part (K := K))) (tuple a))

private theorem sign_zero (N : Type) [AddCommGroup N] (u : ℤˣ) :
    u • (0 : N) = 0 := by
  change (u : ℤ) • (0 : N) = 0
  exact smul_zero _

theorem exterior_block (a : Axes K) : exterior (block a) = tuple a := by
  rw [exterior,MultilinearMap.alternatization_apply,Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [map_one,one_smul]
    exact ordered_block a
  · intro σ _ n
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! e
      exact n (Equiv.ext e)
    have z : ordered.domDomCongr σ (block a) = 0 := by
      change Split.separate (Part (K := K))
        (PiTensorProduct.tprod ℂ (fun j => (block a (σ j)).2 j)) = _
      rw [MultilinearMap.map_coord_zero _ i (Pi.single_eq_of_ne hi.symm _),map_zero]
      rfl
    rw [z]
    exact sign_zero (Slots K) _

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def alternating (v : W K ⊗[ℂ] (M.fin : Type)) :
    (Space K) [⋀^Index K]→ₗ[ℂ] (Gi K → ℂ) :=
  (D.coefficient v).compAlternatingMap exterior

theorem eval_block (v : W K ⊗[ℂ] (M.fin : Type)) (a : Axes K) :
    D.alternating v (block a) = D.scalar a v := by
  rw [alternating,LinearMap.compAlternatingMap_apply,exterior_block,on_tuple]

theorem smooth_form (v : W K ⊗[ℂ] (M.fin : Type)) (s : Index K → Space K) :
    SmoothScalar (D.alternating v s) := D.smooth_all v (exterior s)

theorem form_pull (γ : RationalGroup K) (v : W K ⊗[ℂ] (M.fin : Type))
    (s : Index K → Space K) (x : Gi K) :
    D.alternating (M.bottomAction (JSP1038.diagonal γ).1 v) s x =
      D.alternating v s ((JSP1038.diagonal γ⁻¹).2 * x) := D.pull_all γ v (exterior s) x

theorem separates_form (v : W K ⊗[ℂ] (M.fin : Type))
    (h : ∀ g, D.alternating (M.bottomAction g v) = 0) : v = 0 := by
  apply D.separates_all
  intro g
  rw [← D.eval_block,h]
  rfl

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.degree
#print axioms JSP1038.Direct.Directions.exterior_block
#print axioms JSP1038.Direct.Directions.smooth_form
#print axioms JSP1038.Direct.Directions.form_pull
#print axioms JSP1038.Direct.Directions.separates_form
end
end UnitAlternatingCoefficients

-- AdelicFields
section UnitAdelicFields

/-! Smooth alternating fields on the adelic group. Left rational invariance,
finite level invariance and separation precede passage to the archimedean
quotient. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Adelic.Sections FiniteTensor
open scoped Classical TensorProduct
set_option maxHeartbeats 7200000
variable {K : Type} [Field K] [NumberField K]
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

abbrev Fields (K : Type) [Field K] [NumberField K] :=
  (Space K) [⋀^Index K]→ₗ[ℂ] (Gi K → ℂ)

def atOne : W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] Fields K where
  toFun := D.alternating
  map_add' u v := by
    apply AlternatingMap.ext
    intro s
    exact map_add (Realization.Model.normalize.comp (coord M (D.along (exterior s)))) u v
  map_smul' c v := by
    apply AlternatingMap.ext
    intro s
    exact map_smul (Realization.Model.normalize.comp (coord M (D.along (exterior s)))) c v

def field : W K ⊗[ℂ] (M.fin : Type) →ₗ[ℂ] Gf K → Fields K where
  toFun v y := D.atOne (M.bottomAction y v)
  map_add' u v := by funext y; rw [map_add,map_add,Pi.add_apply]
  map_smul' c v := by funext y; rw [map_smul,map_smul,Pi.smul_apply]; rfl

theorem injective : Function.Injective D.field := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  exact D.separates_form v (fun g => congrFun hv g)

theorem smooth_group (v : W K ⊗[ℂ] (M.fin : Type)) (y : Gf K) (s : Index K → Space K) :
    SmoothScalar (D.field v y s) := D.smooth_form (M.bottomAction y v) s

theorem rt (g : Gf K) (v : W K ⊗[ℂ] (M.fin : Type)) (y : Gf K) :
    D.field (M.bottomAction g v) y = D.field v (y*g) :=
  congrArg D.atOne (congrArg (fun a => a v) (map_mul M.bottomAction y g).symm)

theorem right_level (U : Level K) (x : invariants M.bottomAction U) (y g : Gf K)
    (hg : g ∈ U.val) : D.field x.val (y*g) = D.field x.val y := by
  rw [← D.rt,x.property g hg]

theorem left_rational (γ : RationalGroup K) (v : W K ⊗[ℂ] (M.fin : Type)) (y : Gf K)
    (s : Index K → Space K) (x : Gi K) :
    D.field v ((JSP1038.diagonal γ).1 * y) s ((JSP1038.diagonal γ).2 * x) =
      D.field v y s x := by
  change D.alternating (M.bottomAction (_ * y) v) s _ = _
  rw [map_mul,Module.End.mul_apply,form_pull,← mul_assoc,← Prod.snd_mul,
    ← diag_mul,inv_mul_cancel,diag_one,Prod.snd_one,one_mul]
  rfl

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.injective
#print axioms JSP1038.Direct.Directions.smooth_group
#print axioms JSP1038.Direct.Directions.rt
#print axioms JSP1038.Direct.Directions.right_level
#print axioms JSP1038.Direct.Directions.left_rational
end
end UnitAdelicFields

-- AlternatingCompact
section UnitAlternatingCompact

/-! Extend right translation from diagonal tuples to all alternating
arguments, by naturality of alternatization. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Tangent Matrix AutomorphicRepresentation
open NumberField NumberField.InfinitePlace.Completion
open scoped Classical TensorProduct
set_option maxHeartbeats 4200000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance : AddCommGroup (Slots K) := Module.addCommMonoidToAddCommGroup ℂ

def axesOf (s : Index K → Space K) : Axes K :=
  (fun w => (s (.inl w)).2 (.inl w), fun w => (s (.inr w)).2 (.inr w))

theorem ordered_eq (s : Index K → Space K) : ordered s = tuple (axesOf s) := by
  change Split.separate (Part (K := K))
    (PiTensorProduct.tprod ℂ (fun i => (s i).2 i)) = _
  rw [Split.separate, PiTensorProduct.lift.tprod]
  rfl

theorem sum_eq (v : W K ⊗[ℂ] (M.fin : Type)) (s : Index K → Space K) (x : Gi K) :
    D.alternating v s x = ∑ σ : Equiv.Perm (Index K),
      (Equiv.Perm.sign σ : ℤ) • D.scalar (axesOf (fun i => s (σ i))) v x := by
  change D.coefficient v (exterior s) x = _
  rw [exterior,MultilinearMap.alternatization_apply,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  change D.coefficient v ((Equiv.Perm.sign σ : ℤ) • ordered (fun i => s (σ i))) x = _
  rw [ordered_eq,← on_tuple]
  exact congrFun (map_zsmul (D.coefficient v) (Equiv.Perm.sign σ : ℤ) _) x

def axisR (w : Rv K) (k : SO) (s : Space K) : Space K :=
  (s.1,Function.update s.2 (.inl w) (symmetric k (s.2 (.inl w))))
def axisC (w : Cv K) (k : UnitaryMatrices 2 ℂ) (s : Space K) : Space K :=
  (s.1,Function.update s.2 (.inr w) (ComplexVector.conjugate k (s.2 (.inr w))))

theorem axesR (w : Rv K) (k : SO) (s : Index K → Space K) :
    axesOf (fun i => axisR w k (s i)) =
      shiftR (axesOf s) w (symmetric k ((axesOf s).1 w)) := by
  apply Prod.ext
  · funext i
    by_cases h : i = w
    · subst i; simp [axisR,axesOf,shiftR,Function.update]
    · simp [axisR,axesOf,shiftR,Function.update,h]; rfl
  · funext i; simp [axisR,axesOf,shiftR,Function.update]; rfl

theorem axesC (w : Cv K) (k : UnitaryMatrices 2 ℂ) (s : Index K → Space K) :
    axesOf (fun i => axisC w k (s i)) =
      shiftC (axesOf s) w (ComplexVector.conjugate k ((axesOf s).2 w)) := by
  apply Prod.ext
  · funext i; simp [axisC,axesOf,shiftC,Function.update]; rfl
  · funext i
    by_cases h : i = w
    · subst i; simp [axisC,axesOf,shiftC,Function.update]
    · simp [axisC,axesOf,shiftC,Function.update,h]; rfl

theorem alt_real (w : Rv K) (k : SO) (v : W K ⊗[ℂ] (M.fin : Type))
    (s : Index K → Space K) (x : Gi K) :
    D.alternating v s (x * singlePlace w.val (ringEquivRealOfIsReal w.property) (RealVector.asGL k)) =
      D.alternating v (fun i => axisR w k (s i)) x := by
  rw [sum_eq,sum_eq]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [axesR w k (fun i => s (σ i)),scalar_real]

theorem alt_complex (d : FromSeries M L) (w : Cv K) (k : UnitaryMatrices 2 ℂ)
    (v : W K ⊗[ℂ] (M.fin : Type)) (s : Index K → Space K) (x : Gi K) :
    D.alternating v s (x * singlePlace w.val (ringEquivComplexOfIsComplex w.property) k.val) =
      D.alternating v (fun i => axisC w k (s i)) x := by
  rw [sum_eq,sum_eq]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [axesC w k (fun i => s (σ i)),scalar_complex _ d]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.alt_real
#print axioms JSP1038.Direct.Directions.alt_complex
end
end UnitAlternatingCompact

-- CentralEigen
section UnitCentralEigen

noncomputable section
namespace JSP1038.Direct
open Matrix PiTensorProduct AutomorphicRepresentation Filter Realization.Model Tangent
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 6600000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (d : FromSeries M L)
variable (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p)

include hy in
theorem insert_aut (w : Place K) (x : M.c.V w) : IsAut (insert M y w x) := by
  apply π.aut
  rw [← M.onto]
  refine ⟨_,Submodule.subset_span ⟨Function.update y w x,?_,rfl⟩,rfl⟩
  filter_upwards [hy,Filter.eventually_cofinite_ne w] with p h hp
  rw [Function.update_of_ne hp,h]

include d hy
theorem real_eigen (w : Rv K) (x : (arch K).RW w) :
    RamanujanSelberg.lie (realPlaceEmbedding₂ w) 1
      (insert M y (.inr (.inl w)) (L.real w x)) =
      (-1 : ℂ) • insert M y (.inr (.inl w)) (L.real w x) := by
  obtain ⟨e,J,p,b,h⟩ := real_actions M L d w
  have mem : RealVector.lift (e 0) x ∈ realSeries e := by
    rw [real_series_eq p]
    exact (RealVector.tests p).mem x
  let F := (insertLinear M y (.inr (.inl w))).comp J
  rw [← b x]
  refine (h y hy _ mem (.inr 1)).symm.trans ?_
  change F (RamanujanSelberg.lie (.id _) 1 (RealVector.lift (e 0) x)) = _
  rw [central_real p mem.1,map_smul]
  rfl

theorem complex_eigen (w : Cv K) (x : (arch K).CW w) :
    RamanujanSelberg.lie (complexPlaceAdelicEmbedding w) 1
      (insert M y (.inr (.inr w)) (L.complex w x)) =
      (-2 : ℂ) • insert M y (.inr (.inr w)) (L.complex w x) := by
  obtain ⟨l,J,p,b,h⟩ := complex_actions M L d w
  have mem := (complex_lift l p).2.1 x
  let F := (insertLinear M y (.inr (.inr w))).comp J
  rw [← b x]
  refine (h y hy _ mem (.inr 1)).symm.trans ?_
  change F (RamanujanSelberg.lie (.id _) 1 (complexLift l x)) = _
  rw [central_complex p mem,map_smul]
  rfl

end JSP1038.Direct
#print axioms JSP1038.Direct.insert_aut
#print axioms JSP1038.Direct.real_eigen
#print axioms JSP1038.Direct.complex_eigen
end
end UnitCentralEigen

-- DirectionFlow
section UnitDirectionFlow

noncomputable section
namespace JSP1038.Direct
open Matrix PiTensorProduct AutomorphicRepresentation Filter Realization.Model Tangent Directions
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 6500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (d : FromSeries M L)
variable (y : ∀ p, M.c.V p) (hy : ∀ᶠ p in cofinite, y p = M.e p)

theorem translate_comm {𝕜 : Type} [RCLike 𝕜] (h : ExpLaw 𝕜)
    (j : GL (Fin 2) 𝕜 →* GA K) (t : ℝ) (k : GL (Fin 2) 𝕜)
    (f : AdelicFunction K 2) :
    translateBy (j (flow 𝕜 t)) (translateBy (j k) f) =
      translateBy (j k) (translateBy (j (flow 𝕜 t)) f) := by
  funext g
  change f (g * j (flow 𝕜 t) * j k) = f (g * j k * j (flow 𝕜 t))
  rw [mul_assoc,mul_assoc,← map_mul,← map_mul,flow_comm h]

include d hy
theorem real_flow {w : Rv K} (P : RealDirections M L w)
    (x : (arch K).RW w) (v : Bool → ℂ) (t : ℝ) :
    translateBy (realPlaceEmbedding₂ w (flow ℝ t))
      (insert M y (.inr (.inl w)) (P.eval v x)) =
      Complex.exp (-1 * t) • insert M y (.inr (.inl w)) (P.eval v x) := by
  let A := (insertLinear M y (.inr (.inl w))).comp (IsLinearMap.mk' _ (P.linear x))
  let T := translateBy (realPlaceEmbedding₂ w (flow ℝ t))
  let c := Complex.exp (-1 * t)
  let u : Bool → ℂ := Pi.single false 1
  have first : T (A u) = c • A u := by
    change T (insert M y (.inr (.inl w)) (P.eval (Pi.single false 1) x)) =
      c • insert M y (.inr (.inl w)) (P.eval (Pi.single false 1) x)
    rw [P.test]
    funext g
    apply scalar_integrate (realPlaceEmbedding₂ w) _ (-1) real_law _ (real_eigen d y hy w x) g t
    intro a
    have m := path_real (insert_aut y hy (.inr (.inl w)) (L.real w x)) a w
    simp only [pathR,single_value] at m
    exact m
  have e : T.comp A = c • A := by
    apply real_axes
    · exact first
    · intro k
      let R := translateBy (realPlaceEmbedding₂ w (RealVector.asGL k))
      have rot : A (symmetric k u) = R (A u) := (P.right y hy u x k).symm
      change T (A (symmetric k u)) = c • A (symmetric k u)
      have comm : T (R (A u)) = R (T (A u)) :=
        translate_comm real_law (realPlaceEmbedding₂ w) t _ _
      rw [rot,comm,first,map_smul]
  exact LinearMap.congr_fun e v

theorem complex_flow {w : Cv K} (P : ComplexDirections M L w)
    (x : (arch K).CW w) (v : Option Bool → ℂ) (t : ℝ) :
    translateBy (complexPlaceAdelicEmbedding w (flow ℂ t))
      (insert M y (.inr (.inr w)) (P.eval v x)) =
      Complex.exp (-2 * t) • insert M y (.inr (.inr w)) (P.eval v x) := by
  let A := (insertLinear M y (.inr (.inr w))).comp (IsLinearMap.mk' _ (P.linear x))
  let T := translateBy (complexPlaceAdelicEmbedding w (flow ℂ t))
  let c := Complex.exp (-2 * t)
  let u : Option Bool → ℂ := Pi.single (some false) 1
  have first : T (A u) = c • A u := by
    change T (insert M y (.inr (.inr w)) (P.eval (Pi.single (some false) 1) x)) =
      c • insert M y (.inr (.inr w)) (P.eval (Pi.single (some false) 1) x)
    rw [P.test]
    funext g
    apply scalar_integrate (complexPlaceAdelicEmbedding w) _ (-2) complex_law _ (complex_eigen d y hy w x) g t
    intro a
    have m := path_complex (insert_aut y hy (.inr (.inr w)) (L.complex w x)) a w
    simp only [pathC,single_value] at m
    exact m
  have e : T.comp A = c • A := by
    apply complex_axes
    · exact first
    · intro k
      let R := translateBy (complexPlaceAdelicEmbedding w (ComplexVector.asGL k))
      have rot : A (adjoint k u) = R (A u) := (P.right y hy u x k).symm
      change T (A (adjoint k u)) = c • A (adjoint k u)
      have comm : T (R (A u)) = R (T (A u)) :=
        translate_comm complex_law (complexPlaceAdelicEmbedding w) t _ _
      rw [rot,comm,first,map_smul]
  exact LinearMap.congr_fun e v

end JSP1038.Direct
#print axioms JSP1038.Direct.real_flow
#print axioms JSP1038.Direct.complex_flow
end
end UnitDirectionFlow

-- FlowOutput
section UnitFlowOutput

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model PiTensorProduct AutomorphicRepresentation Filter Tangent Matrix
open NumberField NumberField.InfinitePlace.Completion
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem cancel_flow (a : Axes K) (z : Gi K) (c : ℂ)
    (p : (translateBy (toSlice z).val).comp (D.output a) = c • D.output a)
    (h : scaleArch z * c = 1)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a v (x*z) = D.scalar a v x := by
  have e : D.output a v ((toSlice x).val * (toSlice z).val) = c * D.output a v (toSlice x).val :=
    congrFun (LinearMap.congr_fun p v) (toSlice x).val
  rw [scalar_at,scalar_at,map_mul scaleArch,slice_product,e,mul_assoc,← mul_assoc (scaleArch z),h,
    one_mul]

theorem real_invariant (d : FromSeries M L) (w : Rv K) (t : ℝ) (a : Axes K)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a v (x * pathR w t) = D.scalar a v x := by
  apply D.cancel_flow a _ (Complex.exp (-1 * t)) _ _ v x
  · rw [pathR,single_value]
    apply vectors_ext
    intro b c u hu z
    let y := Split.pair M.fiber u (D.product a b c)
    have h := real_flow d y (Split.tail M.fiber M.e u _ hu) (D.real w) (b w) (a.1 w) t
    have e : insert M y (.inr (.inl w)) ((D.real w).eval (a.1 w) (b w)) = M.T (tprod ℂ y) := by
      change M.T (tprod ℂ (Function.update y (.inr (.inl w)) (y (.inr (.inl w))))) = _
      rw [Function.update_eq_self]
    rw [e] at h
    rw [LinearMap.comp_apply,LinearMap.smul_apply,D.pure _ _ _ u hu]
    exact h
  · rw [pathR,flow_weight _ _ (isometry_extensionEmbeddingOfIsReal w.property) real_law,
      w.property.mult_eq_one,Complex.ofReal_exp,pow_one,← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero

theorem complex_invariant (d : FromSeries M L) (w : Cv K) (t : ℝ) (a : Axes K)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    D.scalar a v (x * pathC w t) = D.scalar a v x := by
  apply D.cancel_flow a _ (Complex.exp (-2 * t)) _ _ v x
  · rw [pathC,single_value]
    apply vectors_ext
    intro b c u hu z
    let y := Split.pair M.fiber u (D.product a b c)
    have h := complex_flow d y (Split.tail M.fiber M.e u _ hu) (D.complex w) (c w) (a.2 w) t
    have e : insert M y (.inr (.inr w)) ((D.complex w).eval (a.2 w) (c w)) = M.T (tprod ℂ y) := by
      change M.T (tprod ℂ (Function.update y (.inr (.inr w)) (y (.inr (.inr w))))) = _
      rw [Function.update_eq_self]
    rw [e] at h
    rw [LinearMap.comp_apply,LinearMap.smul_apply,D.pure _ _ _ u hu]
    exact h
  · rw [pathC,flow_weight _ _ (isometry_extensionEmbedding w.val) complex_law,
      w.property.mult_eq_two,Complex.ofReal_exp,sq,← Complex.exp_add,← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.real_invariant
#print axioms JSP1038.Direct.Directions.complex_invariant
end
end UnitFlowOutput

-- PlaceFrame
section UnitPlaceFrame

/-! Place frames for the noncompact directions, including each scalar direction. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Tangent
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

def Noncentral : Index K → Type
  | .inl _ => Bool
  | .inr _ => Fin 3
instance ncFinite (p : Index K) : Fintype (Noncentral p) := by
  cases p
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype (Fin 3))

def realUnit (i : Bool) : Bool → ℂ := Pi.single i 1

def axisVector : (p : Index K) → Noncentral p → Part p
  | .inl _, i => realUnit i
  | .inr _, i => entries (ComplexVector.axis i)

def insertAxis (a : Axes K) : (p : Index K) → Noncentral p → Axes K
  | .inl w, i => shiftR a w (realUnit i)
  | .inr w, i => shiftC a w (entries (ComplexVector.axis i))

abbrev Frame (K : Type) [Field K] [NumberField K] := Σ p : Index K, Option (Noncentral p)

def frameCurve : Frame K → ℝ → Gi K
  | ⟨.inl w,none⟩ => pathR w
  | ⟨.inr w,none⟩ => pathC w
  | ⟨.inl w,some i⟩ => coordR w i
  | ⟨.inr w,some i⟩ => coordC w i

def frameVector : Frame K → Space K
  | ⟨p,none⟩ => (Pi.single p 1,0)
  | ⟨p,some i⟩ => (0,Pi.single p (axisVector p i))

def project (s : Index K → Frame K) := axesOf (fun p => frameVector (s p))

theorem project_insert (s : Index K → Frame K) (p : Index K) (i : Noncentral p) :
    project (Function.update s p ⟨p,some i⟩) = insertAxis (project s) p i := by
  cases p with
  | inl w =>
    apply Prod.ext
    · funext j
      by_cases h : j = w
      · subst j; simp [insertAxis,project,shiftR,axesOf,frameVector,axisVector,Function.update]; first | rfl | erw [Pi.single_eq_same]
      · simp [insertAxis,project,shiftR,axesOf,Function.update,h]; rfl
    · funext j; simp [insertAxis,project,shiftR,axesOf]; rfl
  | inr w =>
    apply Prod.ext
    · funext j; simp [insertAxis,project,shiftC,axesOf]; rfl
    · funext j
      by_cases h : j = w
      · subst j; simp [insertAxis,project,shiftC,axesOf,frameVector,axisVector,Function.update]; first | rfl | erw [Pi.single_eq_same]
      · simp [insertAxis,project,shiftC,axesOf,Function.update,h]; rfl

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.project_insert
end
end UnitPlaceFrame

-- FrameDerivative
section UnitFrameDerivative

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


variable (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)

def diff (b : Frame K) (a : Axes K) : ℂ :=
  deriv (fun t => D.scalar a v (x * frameCurve b t)) 0

theorem central_diff (d : FromSeries M L) (p : Index K) (a : Axes K) :
    D.diff v x ⟨p,none⟩ a = 0 := by
  cases p with
  | inl w => simp [diff,frameCurve,D.real_invariant d]
  | inr w => simp [diff,frameCurve,D.complex_invariant d]

theorem diff_exists (d : FromSeries M L) (b : Frame K) (a : Axes K) :
    HasDerivAt (fun t => D.scalar a v (x * frameCurve b t)) (D.diff v x b a) 0 := by
  obtain ⟨p,_ | i⟩ := b
  · rw [D.central_diff v x d]
    cases p with
    | inl w => simp only [frameCurve,D.real_invariant d]; exact hasDerivAt_const _ _
    | inr w => simp only [frameCurve,D.complex_invariant d]; exact hasDerivAt_const _ _
  · apply DifferentiableAt.hasDerivAt
    cases p with
    | inl w => exact (D.scalar_jetR a w i v x).differentiableAt
    | inr w => exact (D.scalar_jetC a w i v x).differentiableAt

theorem diff_R (w : Rv K) (i j : Bool) (a : Axes K) :
    D.diff v x ⟨.inl w,some i⟩ (insertAxis a (.inl w) j) =
    scaleArch x * D.derivR a w i j v (toSlice x).val :=
  (D.scalar_jetR _ w i v x).deriv

theorem diff_C (w : Cv K) (i j : Fin 3) (a : Axes K) :
    D.diff v x ⟨.inr w,some i⟩ (insertAxis a (.inr w) j) =
    scaleArch x * D.derivC a w i j v (toSlice x).val :=
  (D.scalar_jetC _ w i v x).deriv

theorem symmetric_diff (d : FromSeries M L) (p : Index K) (i j : Noncentral p) (a : Axes K) :
    D.diff v x ⟨p,some i⟩ (insertAxis a p j) =
    D.diff v x ⟨p,some j⟩ (insertAxis a p i) := by
  cases p with
  | inl w => erw [diff_R,diff_R,(D.equationsR d a w).1 i j]
  | inr w => erw [diff_C,diff_C,(D.equationsC d a w).1 i j]

theorem trace_diff (d : FromSeries M L) (p : Index K) (a : Axes K) :
    ∑ i : Noncentral p, D.diff v x ⟨p,some i⟩ (insertAxis a p i) = 0 := by
  cases p with
  | inl w =>
    change ∑ i : Bool, D.diff v x ⟨.inl w,some i⟩ (insertAxis a (.inl w) i) = 0
    have e := congrFun (LinearMap.congr_fun (D.equationsR d a w).2 v) (toSlice x).val
    rw [Fintype.sum_bool, diff_R,diff_R,add_comm,← mul_add]
    exact (congrArg (scaleArch x * ·) e).trans (mul_zero _)
  | inr w =>
    change ∑ i : Fin 3, D.diff v x ⟨.inr w,some i⟩ (insertAxis a (.inr w) i) = 0
    have e := congrFun (LinearMap.congr_fun (D.equationsC d a w).2 v) (toSlice x).val
    rw [Fin.sum_univ_three,diff_C,diff_C,diff_C,← mul_add,← mul_add]
    exact (congrArg (scaleArch x * ·) e).trans (mul_zero _)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.symmetric_diff
#print axioms JSP1038.Direct.Directions.trace_diff
#print axioms JSP1038.Direct.Directions.diff_exists
end
end UnitFrameDerivative

-- FrameAlternation
section UnitFrameAlternation

noncomputable section
namespace JSP1038.Direct.Directions
open Equiv Realization.Model
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

abbrev Form (K : Type) [Field K] [NumberField K] :=
  (Space K) [⋀^Index K]→ₗ[ℂ] (Gi K → ℂ)

def derivFrame (f : Form K) (x : Gi K) (b : Frame K) (s : Index K → Frame K) : ℂ :=
  deriv (fun t => f (frameVector ∘ s) (x * frameCurve b t)) 0

def exteriorFrame (f : Form K) (x : Gi K) (s : Option (Index K) → Frame K) : ℂ :=
  ∑ j : Option (Index K), (Perm.sign (swap none j) : ℤ) • derivFrame f x (s j) (rest s j)

def traceFrame (f : Form K) (x : Gi K) (p j : Index K) (s : Index K → Frame K) : ℂ :=
  ∑ i : Option (Noncentral p),
    derivFrame f x ⟨p,i⟩ (Function.update s j ⟨p,i⟩)

open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


variable (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)

theorem frame_deriv (d : FromSeries M L) (b : Frame K) (s : Index K → Frame K) :
    derivFrame (D.alternating v) x b s =
    ∑ σ : Perm (Index K), (Perm.sign σ : ℤ) • D.diff v x b (project (s ∘ σ)) := by
  unfold derivFrame
  simp only [sum_eq]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro σ _
  exact (D.diff_exists v x d b (project (s ∘ σ))).const_smul (Perm.sign σ : ℤ)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.frame_deriv
end
end UnitFrameAlternation

-- FrameZero
section UnitFrameZero

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


def matchesAt (b : Frame K) (p : Index K) : Prop :=
  ∃ i : Noncentral p, b = ⟨p,some i⟩

theorem zero_off (p : Index K) (b : Frame K) (h : ¬ matchesAt b p) :
    (frameVector b).2 p = 0 := by
  obtain ⟨q,_ | i⟩ := b
  · rfl
  · have n : p ≠ q := by
      rintro rfl
      exact h ⟨i,rfl⟩
    exact Pi.single_eq_of_ne n _

theorem project_zero (s : Index K → Frame K) (p : Index K) (h : ¬ matchesAt (s p) p)
    (v : W K ⊗[ℂ] (M.fin : Type)) : D.scalar (project s) v = 0 := by
  have z : ordered (fun i => frameVector (s i)) = 0 := by
    change Split.separate (Part (K := K))
      (tprod ℂ (fun i => (frameVector (s i)).2 i)) = _
    rw [MultilinearMap.map_coord_zero (m := fun i => (frameVector (s i)).2 i) _ p (zero_off p _ h),map_zero]
    rfl
  rw [ordered_eq] at z
  rw [← on_tuple,project,z,map_zero]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.project_zero
end
end UnitFrameZero

-- FrameTrace
section UnitFrameTrace

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


open Equiv
variable (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)

theorem contract_ordered (d : FromSeries M L) (p q : Index K) (s : Index K → Frame K) :
    ∑ i : Option (Noncentral p), D.diff v x ⟨p,i⟩
      (project (Function.update s q ⟨p,i⟩)) = 0 := by
  by_cases h : p = q
  · subst q
    rw [Fintype.sum_option]
    simp only [D.central_diff v x d,zero_add,project_insert]
    exact D.trace_diff v x d p _
  · apply Finset.sum_eq_zero
    intro i _
    have z := D.project_zero (Function.update s q ⟨p,i⟩) q (by
      rw [Function.update_self]
      rintro ⟨j,e⟩
      exact h (congrArg Sigma.fst e)) v
    simp [diff,z]

theorem trace_zero (d : FromSeries M L) (p j : Index K) (s : Index K → Frame K) :
    traceFrame (D.alternating v) x p j s = 0 := by
  unfold traceFrame
  simp only [D.frame_deriv v x d]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  have e (i : Option (Noncentral p)) : Function.update s j ⟨p,i⟩ ∘ σ =
      Function.update (s ∘ σ) (σ.symm j) ⟨p,i⟩ := by
    funext k
    by_cases h : k = σ.symm j
    · subst k; simp
    · rw [Function.update_of_ne h,Function.comp_apply,Function.update_of_ne
        (mt σ.eq_symm_apply.mpr h)]
      rfl
  simp only [e,← Finset.smul_sum,D.contract_ordered v x d,smul_zero]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.trace_zero
end
end UnitFrameTrace

-- FrameCurveJet
section UnitFrameCurveJet

noncomputable section
namespace JSP1038.Direct.Directions
open Matrix NumberField Realization.Model Adelic Tangent
open Flat.Triangle (Ambient Parameters)
open scoped Classical ComplexConjugate Matrix.Norms.Elementwise TensorProduct
set_option maxHeartbeats 3300000
variable {K : Type} [Field K] [NumberField K]

open Flat.Triangle (raw)

def location : Index K → InfinitePlace K
  | .inl v => v.val
  | .inr v => v.val

def realLabel (j : Bool) : Fin 3 := if j then 1 else 0

def label : Frame K → AxisLabel
  | ⟨_,none⟩ => none
  | ⟨.inl _,some j⟩ => some (realLabel j)
  | ⟨.inr _,some j⟩ => some j

def frameParam (b : Frame K) : Parameters K := params (location b.1) (label b)
def frameAxis (b : Frame K) := Flat.Triangle.selfVector (frameParam b)

theorem eval_frame (b : Frame K) (t : ℝ) (v : InfinitePlace K) :
    raw (frameCurve b t) v =
      if v = location b.1 then axisPath (label b) t else 1 := by
  by_cases h : v = location b.1
  · rw [ite_eq_left h,h]
    rcases b with ⟨p,_ | j⟩
    · cases p with
      | inl u => exact eval_pathR u t
      | inr u => exact eval_pathC u t
    · cases p with
      | inl u =>
        change Bool at j
        cases j
        · exact (eval_coordR u false t).trans (ComplexVector.which t).1.symm
        · exact (eval_coordR u true t).trans (ComplexVector.which t).2.1.symm
      | inr u => exact eval_coordC u j t
  · rw [ite_eq_right h]
    rcases b with ⟨p,_ | j⟩ <;> cases p <;>
      exact eval_other _ _ h _ _

theorem frame_jet (b : Frame K) :
    HasDerivAt (raw ∘ frameCurve b) (frameAxis b) 0 := by
  apply Flat.Triangle.raw_deriv
  intro v i j
  simp only [Function.comp_apply,eval_frame,frameAxis,frameParam,axis_speed]
  by_cases h : v = location b.1
  · simp only [ite_eq_left h]
    exact axis_jet _ _ _
  · simp only [ite_eq_right h]
    exact hasDerivAt_const _ _

theorem frame_zero (b : Frame K) : frameCurve b 0 = 1 := by
  funext v
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply (InfinitePlace.Completion.isometry_extensionEmbedding v).injective
  have e : raw (frameCurve b 0) v = raw 1 v := by
    simp [eval_frame,axis_initial,Flat.Triangle.raw_one]
  exact congrArg (fun a : Mat => a i j) e

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.frame_jet
#print axioms JSP1038.Direct.Directions.frame_zero
end
end UnitFrameCurveJet

-- AdjointTrace
section UnitAdjointTrace

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Adjoint
variable {n : ℕ}

def moveAt (x : Gi K) (b : Frame K) (t : ℝ) := x * frameCurve b t

def tests (ι : Index K ≃ Fin n) (f : Form K) (s : Fin n → Frame K) (x : Gi K) :=
  f (frameVector ∘ (s ∘ ι)) x

theorem test_trace (ι : Index K ≃ Fin n) (f : Form K) (x : Gi K)
    (h : ∀ p j s, traceFrame f x p j s = 0) (i : Fin n) (s : Fin n → Frame K) :
    ∑ b : Frame K, Adjoint.D moveAt (tests ι f (Function.update s i b)) x b = 0 := by
  have k (b : Frame K) : Function.update s i b ∘ ι =
      Function.update (s ∘ ι) (ι.symm i) b := by
    funext j
    by_cases e : j = ι.symm i
    · subst j; simp
    rw [Function.update_of_ne e,Function.comp_apply,
      Function.update_of_ne (mt ι.eq_symm_apply.mpr e)]
    rfl
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [tests,Adjoint.D,k]
  exact h p (ι.symm i) (s ∘ ι)

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem test_diff (ι : Index K ≃ Fin n) (d : FromSeries M L)
    (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) (s : Fin n → Frame K) (b : Frame K) :
    DifferentiableAt ℝ (fun t => tests ι (D.alternating v) s (moveAt x b t)) 0 := by
  unfold tests moveAt
  simp only [sum_eq]
  apply DifferentiableAt.fun_sum
  intro σ _
  exact (D.diff_exists v x d b (project ((s ∘ ι) ∘ σ))).differentiableAt.const_smul _

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.test_trace
#print axioms JSP1038.Direct.Directions.test_diff
end
end UnitAdjointTrace

-- FrameGenerators
section UnitFrameGenerators

noncomputable section
namespace JSP1038.Direct.Directions
open Matrix NumberField Realization.Model Adelic Tangent
open Flat.Triangle (Ambient Parameters)
open scoped Classical ComplexConjugate Matrix.Norms.Elementwise TensorProduct
set_option maxHeartbeats 3300000
variable {K : Type} [Field K] [NumberField K]

open Adelic.Gram
open Flat.Triangle (tag phase raw)

theorem frame_tag (b : Frame K) (r : ℝ) (x : Gi K) : tag (x * frameCurve b r) = tag x := by
  apply Subtype.ext
  change phase (x * frameCurve b r) = phase x
  rw [Flat.Triangle.phase_mul]
  suffices phase (frameCurve b r) = 1 by rw [this,mul_one]
  funext v
  by_cases h : v.IsReal
  · change orient v (frameCurve b r) = 1
    rw [orient_real v h]
    apply (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (eval_det v (frameCurve b r))))).mpr
    change (raw (frameCurve b r) v).det = (‖(raw (frameCurve b r) v).det‖ : ℂ)
    rw [eval_frame]; split
    · exact axis_positive _ _
    · simp
  · simp [phase,orient,h]

theorem frame_span (w : InfinitePlace K) :
    Submodule.span ℝ (Set.range (Flat.Triangle.projectTangent w ∘ frameAxis)) = ⊤ := by
  apply Flat.Triangle.span_parameters w frameParam
  · intro v
    by_cases h : v.IsReal
    · exact ⟨⟨.inl ⟨v,h⟩,none⟩,rfl⟩
    · exact ⟨⟨.inr ⟨v,by simpa using h⟩,none⟩,rfl⟩
  · intro v
    by_cases h : v.IsReal
    · exact ⟨⟨.inl ⟨v,h⟩,some false⟩,rfl⟩
    · exact ⟨⟨.inr ⟨v,by simpa using h⟩,some (0 : Fin 3)⟩,rfl⟩
  · intro v
    by_cases h : v.IsReal
    · exact ⟨⟨.inl ⟨v,h⟩,some true⟩,rfl⟩
    · exact ⟨⟨.inr ⟨v,by simpa using h⟩,some (1 : Fin 3)⟩,rfl⟩
  · intro v h
    exact ⟨⟨.inr ⟨v,h⟩,some (2 : Fin 3)⟩,rfl⟩

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.frame_tag
#print axioms JSP1038.Direct.Directions.frame_span
end
end UnitFrameGenerators

-- FrameComponents
section UnitFrameComponents

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
set_option maxHeartbeats 2700000

def components : (p : Index K) → Part p → Noncentral p → ℂ
  | .inl _, v => v
  | .inr _, v => ![v none,(v (some false) + v (some true))/2,
      (v (some true) - v (some false))*Complex.I/2]

theorem reconstruct_part (p : Index K) (v : Part p) :
    ∑ i : Noncentral p, components p v i • axisVector p i = v := by
  cases p with
  | inl w =>
    change ∑ i : Bool, v i • realUnit i = v
    funext j
    change Bool at j
    cases j <;> simp [realUnit,Pi.single_apply]
  | inr w =>
    change ∑ i : Fin 3, components (.inr w) v i • entries (ComplexVector.axis i) = v
    funext j
    change Option Bool at j
    rcases j with _|(_|_) <;>
      norm_num [Fin.sum_univ_three,components,entries,ComplexVector.axis,splitH,cross] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.reconstruct_part
end
end UnitFrameComponents

-- FrameExpansion
section UnitFrameExpansion

noncomputable section
namespace JSP1038.Direct.Directions
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

def frameCoeff (v : Space K) : Frame K → ℂ
  | ⟨p,none⟩ => v.1 p
  | ⟨p,some i⟩ => components p (v.2 p) i

theorem frame_expand (v : Space K) :
    ∑ b : Frame K, frameCoeff v b • frameVector b = v := by
  rw [Fintype.sum_sigma]
  apply Prod.ext
  · funext p
    simp only [Prod.fst_sum, Finset.sum_apply, Fintype.sum_option, Prod.fst_add,Pi.add_apply,Prod.smul_fst,Pi.smul_apply,
      frameCoeff,frameVector]
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · simp
    · intro q _ h; simp [Pi.single_eq_of_ne (Ne.symm h)]
  · funext p
    simp only [Prod.snd_sum, Finset.sum_apply, Fintype.sum_option, Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,
      frameCoeff,frameVector]
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · simpa only [Pi.zero_apply,smul_zero,zero_add,Pi.single_eq_same] using reconstruct_part p (v.2 p)
    · intro q _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.frame_expand
end
end UnitFrameExpansion

-- FrameDensity
section UnitFrameDensity

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
set_option maxHeartbeats 1500000

def density (f : Fields K) (x : Gi K) : ℝ :=
  ∑ s : Index K → Frame K, ‖f (frameVector ∘ s) x‖ ^ 2

theorem density_nonneg (f : Fields K) (x : Gi K) : 0 ≤ density f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem density_continuous (f : Fields K) (h : ∀ s, SmoothScalar (f s)) :
    Continuous (density f) := by
  unfold density
  exact continuous_finsetSum _ fun s _ => (continuous_scalar (h _)).norm.pow 2

theorem frame_detects (f : Fields K) (x : Gi K)
    (h : ∀ r : Index K → Frame K, f (frameVector ∘ r) x = 0)
    (s : Index K → Space K) : f s x = 0 := by
  let a (i : Index K) (b : Frame K) := frameCoeff (s i) b • frameVector b
  have eq : s = fun i => ∑ b, a i b := funext fun i => (frame_expand (s i)).symm
  change f.toMultilinearMap s x = 0
  rw [eq,MultilinearMap.map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [show (fun i => a i (r i)) =
      (fun i => frameCoeff (s i) (r i) • (frameVector ∘ r) i) from rfl,
    MultilinearMap.map_smul_univ,Pi.smul_apply]
  exact (congrArg (_ • ·) (h r)).trans (smul_zero _)

theorem density_zero (f : Fields K) (x : Gi K) :
    density f x = 0 ↔ ∀ s, f s x = 0 := by
  constructor
  · intro z
    apply frame_detects
    intro r
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (show ∑ s : Index K → Frame K, ‖f (frameVector ∘ s) x‖ ^ 2 = 0 from z) r (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)
  · intro h; simp [density,h]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.density_continuous
#print axioms JSP1038.Direct.Directions.density_zero
end
end UnitFrameDensity

-- AdjointPair
section UnitAdjointPair

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 920000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open scoped ComplexConjugate
open Triangle (values values_d values_jet Family)
variable {n : ℕ}

def pair (ι : Index K ≃ Fin n) (f : Form K) (u : Family w n) (x : Gi K) : ℂ :=
  ∑ s : Fin n → Frame K, conj (tests ι f s x) * values w u frameAxis s x

def flowProduct (ι : Index K ≃ Fin (n+1)) (f : Form K) (u : Family w n)
    (s : Fin (n+1) → Frame K) (i : Fin (n+1)) : Gi K → ℂ :=
  Adjoint.current (tests ι f) (values w u frameAxis) s i

theorem pair_self (ι : Index K ≃ Fin n) (f : Fields K) (u : Family w n)
    (x : Gi K) (h : ∀ s, values w u frameAxis s x = tests ι f s x) :
    pair w ι f u x = (density f x : ℂ) := by
  let e : (Fin n → Frame K) ≃ (Index K → Frame K) :=
    Equiv.arrowCongr ι.symm (Equiv.refl _)
  rw [pair,density,Complex.ofReal_sum,← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ



theorem pair_d (ι : Index K ≃ Fin (n+1)) (d : FromSeries M L)
    (v : W K ⊗[ℂ] (M.fin : Type)) (u : Family w n) (x : Gi K) :
    pair w ι (D.alternating v) (Triangle.familyD w u) x =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val • ∑ s : Fin (n+1) → Frame K,
        Adjoint.D moveAt (flowProduct w ι (D.alternating v) u s i) x (s i) := by
  have e := values_d w u frameAxis frameCurve frame_zero frame_tag frame_jet
    (fun b => Triangle.self_adj (frameParam b)) x
  have h := Adjoint.divergence moveAt x (fun b => by rw [moveAt,frame_zero,mul_one])
    (tests ι (D.alternating v)) (values w u frameAxis)
    (D.test_diff ι d v x) (fun s b =>
      (values_jet w u frameAxis frameCurve frame_zero frame_tag frame_jet x s b).differentiableAt)
    (test_trace ι _ x (D.trace_zero v x d))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (conj (tests ι (D.alternating v) s x) * ·) (e s)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.pair_self
#print axioms JSP1038.Direct.Directions.pair_d
end
end UnitAdjointPair

-- FrameHorizontal
section UnitFrameHorizontal

noncomputable section
namespace JSP1038.Direct.Directions
open Matrix NumberField Realization.Model Adelic Tangent
open Flat.Triangle (Ambient Parameters)
open scoped Classical ComplexConjugate Matrix.Norms.Elementwise TensorProduct
set_option maxHeartbeats 3300000
variable {K : Type} [Field K] [NumberField K]

open Flat.Triangle (horizontal projectTangent selfVector spike)

theorem params_real (b : Frame K) (v : InfinitePlace K) (h : v.IsReal) :
    ((frameParam b).2.2 v).im = 0 := by
  rcases b with ⟨p,_ | j⟩
  · simp [frameParam,label,params,spike]
  · cases p with
    | inl u =>
      change Bool at j
      cases j <;> norm_num [frameParam,label,realLabel,params,spike,Pi.single_apply]
      split <;> simp
    | inr u =>
      have n : v ≠ u.val := real_complex_ne ⟨v,h⟩ u
      change Fin 3 at j
      fin_cases j <;> simp [frameParam,label,params,spike,location,n]

def projected : AxisLabel → Mat
  | none => 0
  | some j => ComplexVector.axis j

theorem projected_speed (j : AxisLabel) :
    speed j - ((speed j).trace / 2) • (1 : Mat) = projected j := by
  rcases j with _|k
  · norm_num [speed,projected,trace_fin_two]
  · fin_cases k <;> simp [speed,projected,ComplexVector.axis,splitH,cross,trace_fin_two]

theorem horizontal_label (w : InfinitePlace K) (b : Frame K) (v : InfinitePlace K) :
    horizontal w v (projectTangent w (frameAxis b)) =
      if v = location b.1 then projected (label b) else 0 := by
  rw [frameAxis,Flat.Triangle.coord_horizontal w _ v (params_real b v),frameParam,axis_speed]
  split
  · exact projected_speed _
  · simp

theorem location_injective : Function.Injective (location (K := K)) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (real_complex_ne i j e).elim
  · exact (real_complex_ne j i e.symm).elim
  · exact congrArg Sum.inr (Subtype.ext e)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.horizontal_label
#print axioms JSP1038.Direct.Directions.location_injective
end
end UnitFrameHorizontal

-- CompactMotion
section UnitCompactMotion

/-! Formulate right covariance with the actual complex matrices of the
adelic group. It is stable under products, without a choice of coordinates
on the quotient. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Tangent Matrix AutomorphicRepresentation Adelic
open NumberField NumberField.InfinitePlace.Completion
open scoped Classical TensorProduct
set_option maxHeartbeats 5800000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def Motion (g : Gi K) (f : Space K → Space K) : Prop :=
  (∀ s, (f s).1 = s.1) ∧
  (∀ s (i : Rv K), evalArch i.val g * plane (s.2 (.inl i)) =
    plane ((f s).2 (.inl i)) * evalArch i.val g) ∧
  (∀ s (i : Cv K), evalArch i.val g * traceless (s.2 (.inr i)) =
    traceless ((f s).2 (.inr i)) * evalArch i.val g)

def Covariant (g : Gi K) : Prop :=
  ∃ f, Motion g f ∧ ∀ v s x, D.alternating v s (x*g) = D.alternating v (f ∘ s) x

theorem cov_one : D.Covariant 1 := by
  refine ⟨id,⟨fun _ => rfl,?_,?_⟩,fun v s x => ?_⟩ <;> simp

theorem cov_mul {g h : Gi K} (p : D.Covariant g) (q : D.Covariant h) :
    D.Covariant (g*h) := by
  obtain ⟨f,⟨f₀,fr,fc⟩,a⟩ := p
  obtain ⟨j,⟨j₀,jr,jc⟩,b⟩ := q
  refine ⟨f ∘ j,⟨fun s => (f₀ _).trans (j₀ s),?_,?_⟩,?_⟩
  · intro s i
    rw [map_mul,mul_assoc,jr,← mul_assoc,fr,mul_assoc]
    rfl
  · intro s i
    rw [map_mul,mul_assoc,jc,← mul_assoc,fc,mul_assoc]
    rfl
  · intro v s x
    rw [← mul_assoc,b,a]
    rfl

theorem rotate_plane (k : SO) (v : Bool → ℂ) :
    rotation k * plane v = plane (symmetric k v) * rotation k := by
  have e : plane (symmetric k v) = rotation k * plane v * rotation k⁻¹ := by
    apply plane_reconstruct
    · rw [tr, trace_fin_two]
      exact add_neg_cancel _
    · have h : (plane v)ᵀ = plane v := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [rotation_inv, transpose_mul, transpose_transpose, transpose_mul, h, mul_assoc]
  rw [e,mul_assoc (rotation k * _),← map_mul,inv_mul_cancel,map_one,mul_one]

theorem cov_real (w : Rv K) (k : SO) : D.Covariant (Direct.atReal w k) := by
  refine ⟨axisR w k,⟨fun _ => rfl,?_,?_⟩,D.alt_real w k⟩
  · intro s i
    by_cases h : i = w
    · subst i
      rw [eval_real]
      simpa [axisR,Function.update] using rotate_plane k (s.2 (.inl w))
    · have t : i.val ≠ w.val := fun e => h (Subtype.ext e)
      rw [Direct.atReal,eval_other _ _ t,one_mul,mul_one]
      simp [axisR,Function.update,h]
  · intro s i
    rw [Direct.atReal,eval_other _ _ (real_complex_ne w i).symm,one_mul,mul_one]
    simp [axisR,Function.update]

theorem cov_complex (d : FromSeries M L) (w : Cv K) (k : UnitaryMatrices 2 ℂ) :
    D.Covariant (Direct.atComplex w k) := by
  refine ⟨axisC w k,⟨fun _ => rfl,?_,?_⟩,D.alt_complex d w k⟩
  · intro s i
    rw [Direct.atComplex,eval_other _ _ (real_complex_ne i w),one_mul,mul_one]
    simp [axisC,Function.update]
  · intro s i
    by_cases h : i = w
    · subst i
      rw [eval_complex]
      have h : ∀ v, k.val.val * traceless v =
          traceless (ComplexVector.conjugate k v) * k.val.val := by
        intro v
        rw [ComplexVector.conjugate_eq,mul_assoc (k.val.val * _),
          mem_unitaryGroup_iff'.mp k.property,mul_one]
      simpa [axisC,Function.update] using h (s.2 (.inr w))
    · have t : i.val ≠ w.val := fun e => h (Subtype.ext e)
      rw [Direct.atComplex,eval_other _ _ t,one_mul,mul_one]
      simp [axisC,Function.update,h]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.cov_mul
#print axioms JSP1038.Direct.Directions.cov_real
#print axioms JSP1038.Direct.Directions.cov_complex
end
end UnitCompactMotion

-- TangentMotion
section UnitTangentMotion

/-! Canonical transport of the coordinates. It is defined on all matrices,
and agrees with the geometric adjoint action whenever Motion holds. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Matrix Realization.Model
open scoped Classical
set_option maxHeartbeats 4300000
variable {K : Type} [Field K] [NumberField K]

def move (g : Gi K) (s : Space K) : Space K :=
  (s.1,fun i => match i with
   | .inl w => Tangent.row (evalArch w.val g * plane (s.2 (.inl w)) * evalArch w.val g⁻¹)
   | .inr w => entries (evalArch w.val g * traceless (s.2 (.inr w)) * evalArch w.val g⁻¹))

theorem unique_move {g : Gi K} {f : Space K → Space K} (h : Motion g f) :
    move g = f := by
  funext s
  refine Prod.ext (h.1 s).symm ?_
  funext i
  cases i with
  | inl w =>
    change Tangent.row (evalArch w.val g * plane (s.2 (.inl w)) * evalArch w.val g⁻¹) = _
    rw [h.2.1,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    funext b
    cases b <;> rfl
  | inr w =>
    change entries (evalArch w.val g * traceless (s.2 (.inr w)) * evalArch w.val g⁻¹) = _
    rw [h.2.2,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    exact entries_left _

theorem move_one : move (1 : Gi K) = id :=
  unique_move ⟨fun _ => rfl,by simp,by simp⟩

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.unique_move
#print axioms JSP1038.Direct.Directions.move_one
end
end UnitTangentMotion

-- TangentComparison
section UnitTangentComparison

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

def partMap (p : Index K) : Triangle.Space w →ₗ[ℝ] Part p :=
  match p with
  | .inl v => (Tangent.row.restrictScalars ℝ).comp (Triangle.horizontal w v.val)
  | .inr v => (entries.restrictScalars ℝ).comp (Triangle.horizontal w v.val)

def tangent : Triangle.Space w →ₗ[ℝ] Space K :=
  LinearMap.prod 0 (LinearMap.pi (partMap w))

theorem tangent_real (s : Triangle.Space w) (i : Rv K) :
    plane ((tangent w s).2 (.inl i)) = Triangle.horizontal w i.val s :=
  plane_reconstruct _ (Triangle.horizontal_trace w i.val s)
    (Triangle.horizontal_symm w i.val i.property s)

theorem tangent_complex (s : Triangle.Space w) (i : Cv K) :
    traceless ((tangent w s).2 (.inr i)) = Triangle.horizontal w i.val s :=
  Tangent.reconstruct _ (Triangle.horizontal_trace w i.val s)

theorem tangent_move (g : Gi K) (hg : atInfinity g) (s : Triangle.Space w) :
    move g (tangent w s) = tangent w (Triangle.forward w g s) := by
  refine Prod.ext rfl ?_
  funext p
  cases p with
  | inl v =>
    change Tangent.row (evalArch v.val g * plane ((tangent w s).2 (.inl v)) *
        evalArch v.val g⁻¹) = _
    rw [tangent_real,← Triangle.horizontal_transport w g hg,mul_assoc,
        ← map_mul,mul_inv_cancel,map_one,mul_one]
    rfl
  | inr v =>
    change entries (evalArch v.val g * traceless ((tangent w s).2 (.inr v)) *
        evalArch v.val g⁻¹) = _
    rw [tangent_complex,← Triangle.horizontal_transport w g hg,mul_assoc,
        ← map_mul,mul_inv_cancel,map_one,mul_one]
    rfl

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.tangent_move
end
end UnitTangentComparison

-- TangentAxis
section UnitTangentAxis

noncomputable section
namespace JSP1038.Direct.Directions
open Matrix NumberField Realization.Model Adelic Tangent
open Flat.Triangle (Ambient Parameters)
open scoped Classical ComplexConjugate Matrix.Norms.Elementwise TensorProduct
set_option maxHeartbeats 3300000
variable {K : Type} [Field K] [NumberField K]

open Flat.Triangle (horizontal projectTangent)
theorem tangent_axis (w : InfinitePlace K) (b : Frame K) :
    (tangent w (projectTangent w (frameAxis b))).2 = (frameVector b).2 := by
  funext p
  have hr (v : Rv K) :
      (tangent w (projectTangent w (frameAxis b))).2 (.inl v) =
        Tangent.row (if v.val = location b.1 then projected (label b) else 0) :=
    congrArg Tangent.row (horizontal_label w b v.val)
  have hc (v : Cv K) :
      (tangent w (projectTangent w (frameAxis b))).2 (.inr v) =
        entries (if v.val = location b.1 then projected (label b) else 0) :=
    congrArg entries (horizontal_label w b v.val)
  by_cases h : p = b.1
  · subst p
    rcases b with ⟨p,_ | i⟩
    · cases p with
      | inl v => rw [hr]; simp [location,label,projected,frameVector]; rfl
      | inr v => rw [hc]; simp [location,label,projected,frameVector]; rfl
    · cases p with
      | inl v =>
        rw [hr]
        change Bool at i
        simp only [frameVector,Pi.single_eq_same]
        funext j
        change Bool at j
        cases i <;> cases j <;> simp [location,label,projected,realLabel,axisVector,
          realUnit,ComplexVector.axis,splitH,cross,Tangent.row]
      | inr v =>
        rw [hc]
        simp only [frameVector,Pi.single_eq_same,location,ite_true]
        rfl
  · have q : location p ≠ location b.1 := fun e => h (location_injective e)
    have z : (frameVector b).2 p = 0 := by
      rcases b with ⟨i,_|j⟩
      · rfl
      · exact Pi.single_eq_of_ne h _
    rw [z]
    cases p with
    | inl v => rw [hr]; have n : v.val ≠ location b.1 := q; rw [ite_eq_right n,map_zero]; rfl
    | inr v => rw [hc]; have n : v.val ≠ location b.1 := q; rw [ite_eq_right n,map_zero]; rfl

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.tangent_axis
end
end UnitTangentAxis

-- PlaceSymmetry
section UnitPlaceSymmetry

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 900000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


open Equiv
variable (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)

def paired (p : Index K) (s : Index K → Frame K) (b c : Frame K) : ℂ :=
  if b.1 = p then D.diff v x b (project (Function.update s p c)) else 0

theorem inactive (d : FromSeries M L) (p : Index K) (s : Index K → Frame K)
    (b c : Frame K) (h : ¬ matchesAt b p) : D.paired v x p s b c = 0 := by
  unfold paired
  split
  · next e =>
      obtain ⟨q,_ | i⟩ := b
      · exact D.central_diff v x d _ _
      · change q = p at e
        subst q
        exact (h ⟨i,rfl⟩).elim
  · rfl

theorem missing (p : Index K) (s : Index K → Frame K)
    (b c : Frame K) (h : ¬ matchesAt c p) : D.paired v x p s b c = 0 := by
  have z := D.project_zero (Function.update s p c) p (by rw [Function.update_self]; exact h) v
  simp [paired,diff,z]

theorem paired_symm (d : FromSeries M L) (p : Index K) (s : Index K → Frame K)
    (b c : Frame K) : D.paired v x p s b c = D.paired v x p s c b := by
  by_cases h : matchesAt b p
  · by_cases k : matchesAt c p
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨j,rfl⟩ := k
      simp only [paired,ite_true,project_insert]
      exact D.symmetric_diff v x d p i j _
    · rw [missing _ _ _ _ _ _ _ k,inactive _ _ _ d _ _ _ _ k]
  · rw [inactive _ _ _ d _ _ _ _ h,missing _ _ _ _ _ _ _ h]

def orderedDiff (s : Option (Index K) → Frame K) : ℂ :=
  D.diff v x (s none) (project (s ∘ some))

theorem antisym_zero (d : FromSeries M L) (s : Option (Index K) → Frame K) :
    ∑ σ : Perm (Option (Index K)), (Perm.sign σ : ℤ) • D.orderedDiff v x (s ∘ σ) = 0 := by
  refine slot_cancel (I := Index K) (B := Frame K) Sigma.fst (D.orderedDiff v x) ?_ s
  intro u p
  have h : (u ∘ swap none (some p)) ∘ some = Function.update (u ∘ some) p (u none) := by
    funext j
    by_cases e : j = p
    · subst j; simp
    · rw [Function.update_of_ne e]
      simp [swap_apply_def,e]
  unfold orderedDiff
  rw [h,Function.comp_apply,swap_apply_left]
  have t := D.paired_symm v x d p (u ∘ some) (u (some p)) (u none)
  unfold paired at t
  have k : Function.update (u ∘ some) p (u (some p)) = u ∘ some := Function.update_eq_self _ _
  rw [k] at t
  exact t

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.antisym_zero
end
end UnitPlaceSymmetry

-- FrameClosed
section UnitFrameClosed

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


open Equiv
variable (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)

theorem frame_closed (d : FromSeries M L) (s : Option (Index K) → Frame K) :
    exteriorFrame (D.alternating v) x s = 0 := by
  unfold exteriorFrame
  simp only [D.frame_deriv v x d]
  rw [split_extra (fun b t => D.diff v x b (project t)) s]
  exact D.antisym_zero v x d s

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.frame_closed
end
end UnitFrameClosed

-- CompactProduct
section UnitCompactProduct

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Tangent Matrix AutomorphicRepresentation Adelic NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5200000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)

theorem cov_single (d : FromSeries M L) (g : Gi K) (w : InfinitePlace K) (h : CompactAt g w) :
    D.Covariant (Function.update (1 : Gi K) w (g w)) := by
  rcases w.isReal_or_isComplex with a|a
  · obtain ⟨k,e⟩ := real_at g ⟨w,a⟩ h
    exact e ▸ D.cov_real ⟨w,a⟩ k
  · obtain ⟨k,e⟩ := complex_at g ⟨w,a⟩ h
    exact e ▸ D.cov_complex d ⟨w,a⟩ k

def restrictTo (g : Gi K) (S : Finset (InfinitePlace K)) : Gi K :=
  fun w => if w ∈ S then g w else 1

theorem cov_restrict (d : FromSeries M L) (g : Gi K) (h : ∀ w, CompactAt g w)
    (S : Finset (InfinitePlace K)) : D.Covariant (restrictTo g S) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : restrictTo g ∅ = 1 := by funext w; simp [restrictTo]
    rw [e]
    exact D.cov_one
  | @insert w S hw ih =>
    have e : restrictTo g (Insert.insert w S) =
        Function.update (1 : Gi K) w (g w) * restrictTo g S := by
      funext v
      by_cases hv : v = w
      · subst v; simp [restrictTo,hw]
      · simp [restrictTo,hv]
    rw [e]
    exact D.cov_mul (D.cov_single d g w (h w)) ih

theorem compact (d : FromSeries M L) (g : Gi K) (h : ∀ w, CompactAt g w) : D.Covariant g := by
  have e : restrictTo g Finset.univ = g := by funext w; simp [restrictTo]
  exact e ▸ D.cov_restrict d g h Finset.univ

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.compact
end
end UnitCompactProduct

-- FlowMotion
section UnitFlowMotion

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Tangent Matrix AutomorphicRepresentation Adelic NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5400000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)

theorem scalar_motion (z : Gi K)
    (h : ∀ w, ∃ c : ℂ, evalArch w z = c • (1 : Mat)) : Motion z id := by
  have e (w : InfinitePlace K) (X : Mat) : evalArch w z * X = X * evalArch w z := by
    obtain ⟨c,hc⟩ := h w
    rw [hc,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one]
  exact ⟨fun _ => rfl,fun _ i => e i.val _,fun _ i => e i.val _⟩

theorem cov_dilated (d : FromSeries M L) (g : Gi K)
    (w : InfinitePlace K) (r : ℝ) (hr : 0 < r)
    (p : (evalArch w g)ᴴ * evalArch w g = (r : ℂ)^2 • (1 : Mat) ∧
      (w.IsReal → (evalArch w g).det = (r : ℂ)^2))
    (z : Gi K) (cov : D.Covariant z)
    (e : evalArch w z = (r : ℂ) • (1 : Mat)) (u : ∀ v, v ≠ w → z v = 1) :
    D.Covariant (Function.update (1 : Gi K) w (g w)) := by
  have h := D.cov_single d (g * z⁻¹) w (factor_at g z w r hr p e)
  have a : Function.update (1 : Gi K) w ((g * z⁻¹) w) * z =
      Function.update (1 : Gi K) w (g w) := by
    funext v
    by_cases hv : v = w
    · subst v; simp
    · simp [hv,u v hv]
  rw [← a]
  exact D.cov_mul h cov

theorem cov_pieces (g : Gi K)
    (h : ∀ w, D.Covariant (Function.update (1 : Gi K) w (g w)))
    (S : Finset (InfinitePlace K)) : D.Covariant (restrictTo g S) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : restrictTo g ∅ = 1 := by funext w; simp [restrictTo]
    rw [e]
    exact D.cov_one
  | @insert w S hw ih =>
    have e : restrictTo g (Insert.insert w S) =
        Function.update (1 : Gi K) w (g w) * restrictTo g S := by
      funext v
      by_cases hv : v = w
      · subst v; simp [restrictTo,hw]
      · simp [restrictTo,hv]
    rw [e]
    exact D.cov_mul (h w) ih

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.scalar_motion
#print axioms JSP1038.Direct.Directions.cov_dilated
#print axioms JSP1038.Direct.Directions.cov_pieces
end
end UnitFlowMotion

-- InfinityAction
section UnitInfinityAction

/-! Covariance for the precise right relation in the tower, including its
single common positive real dilation. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Tangent Matrix AutomorphicRepresentation Adelic NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5800000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)

theorem cov_pathR (d : FromSeries M L) (w : Rv K) (t : ℝ) :
    D.Covariant (pathR w t) := by
  refine ⟨id,scalar_motion _ ?_,?_⟩
  · intro v
    by_cases h : v = w.val
    · subst v; exact ⟨_,eval_pathR w t⟩
    · refine ⟨1,?_⟩
      rw [pathR,eval_other _ _ h,one_smul]
  · intro v s x
    rw [sum_eq,sum_eq]
    apply Finset.sum_congr rfl
    intro σ _
    rw [D.real_invariant d]
    rfl

theorem cov_pathC (d : FromSeries M L) (w : Cv K) (t : ℝ) :
    D.Covariant (pathC w t) := by
  refine ⟨id,scalar_motion _ ?_,?_⟩
  · intro v
    by_cases h : v = w.val
    · subst v; exact ⟨_,eval_pathC w t⟩
    · refine ⟨1,?_⟩
      rw [pathC,eval_other _ _ h,one_smul]
  · intro v s x
    rw [sum_eq,sum_eq]
    apply Finset.sum_congr rfl
    intro σ _
    rw [D.complex_invariant d]
    rfl

theorem at_infinity (d : FromSeries M L) (g : Gi K) (h : atInfinity g) :
    D.Covariant g := by
  obtain ⟨r,hr,p⟩ := h
  have e : restrictTo g Finset.univ = g := by funext w; simp [restrictTo]
  refine e ▸ D.cov_pieces g ?_ Finset.univ
  intro w
  rcases w.isReal_or_isComplex with a | a
  · apply D.cov_dilated d g w r hr (p w) _ (D.cov_pathR d ⟨w,a⟩ (Real.log r))
    · simpa only [Real.exp_log hr] using eval_pathR (K := K) ⟨w,a⟩ (Real.log r)
    · intro v hv; simp [pathR,singlePlace,hv]
  · apply D.cov_dilated d g w r hr (p w) _ (D.cov_pathC d ⟨w,a⟩ (Real.log r))
    · simpa only [Real.exp_log hr] using eval_pathC (K := K) ⟨w,a⟩ (Real.log r)
    · intro v hv; simp [pathC,singlePlace,hv]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.at_infinity
end
end UnitInfinityAction

-- TangentSample
section UnitTangentSample

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open ArtinSoluble.X.PoincareLemmaSymmetricSpace
open scoped ContDiff

def order : Index K ≃ Fin (bottomDegree K) := Fintype.equivFinOfCardEq degree

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

def sample (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K) :
    Coeff (Triangle.Space w) (bottomDegree K) :=
  makeContinuous (AlternatingMap.domDomCongr order
    ((Flat.toReal ((LinearMap.proj x).compAlternatingMap (D.alternating v))).compLinearMap
      (tangent w)))

theorem sample_apply (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)
    (u : Fin (bottomDegree K) → Triangle.Space w) :
    D.sample w v x u = D.alternating v (fun i => tangent w (u (order i))) x := rfl

theorem sample_smooth (v : W K ⊗[ℂ] (M.fin : Type)) (e : Triangle.Tag K) :
    ContDiff ℝ ∞ (fun s => D.sample w v (Triangle.sectionAt w e s)) := by
  apply smooth_of_apply
  intro u
  simp only [sample_apply]
  exact smooth_family (D.smooth_form _ _) (Triangle.section_family w e contDiff_id)

theorem sample_covariant (d : FromSeries M L) (v : W K ⊗[ℂ] (M.fin : Type))
    (x b : Gi K) (h : atInfinity b) :
    D.sample w v (x*b) = (D.sample w v x).compContinuousLinearMap (Triangle.forward w b) := by
  obtain ⟨f,hf,t⟩ := D.at_infinity d b h
  apply ContinuousAlternatingMap.ext
  intro u
  change D.sample w v (x*b) u = D.sample w v x (Triangle.forward w b ∘ u)
  simp only [sample_apply,t,← unique_move hf,Function.comp_def,tangent_move w b h]

theorem sample_range (d : FromSeries M L) (v : W K ⊗[ℂ] (M.fin : Type)) :
    D.sample w v ∈ Set.range (Triangle.readAt w (bottomDegree K)) :=
  (Triangle.read_range w _).mpr ⟨D.sample_smooth w v,D.sample_covariant w d v⟩

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.sample_smooth
#print axioms JSP1038.Direct.Directions.sample_covariant
#print axioms JSP1038.Direct.Directions.sample_range
end
end UnitTangentSample

-- FrameExteriorOrder
section UnitFrameExteriorOrder

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Equiv

def frameTerm (f : Fields K) (x : Gi K) (b : Frame K)
    (s : Fin (bottomDegree K) → Frame K) : ℂ :=
  derivFrame f x b (s ∘ order)

theorem frameTerm_perm (f : Fields K) (x : Gi K) (b : Frame K)
    (s : Fin (bottomDegree K) → Frame K) (σ : Perm (Fin (bottomDegree K))) :
    frameTerm f x b (s ∘ σ) = (Perm.sign σ : ℤ) • frameTerm f x b s := by
  let a := AlternatingMap.domDomCongr order f
  have h : f (frameVector ∘ ((s ∘ σ) ∘ order)) =
      (Perm.sign σ : ℤ) • f (frameVector ∘ (s ∘ order)) := a.map_perm (frameVector ∘ s) σ
  unfold frameTerm derivFrame
  rw [h]
  rcases Int.units_eq_one_or (Perm.sign σ) with e|e
  · simp [e]
  · rw [e]
    simp only [neg_smul,one_smul,Units.val_neg,Units.val_one]
    exact deriv.neg (f := fun t : ℝ => f (frameVector ∘ (s ∘ order)) (x * frameCurve b t)) (x := 0)

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem standard_closed (d : FromSeries M L) (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)
    (s : Fin (bottomDegree K + 1) → Frame K) :
    ∑ i : Fin (bottomDegree K + 1), (-1 : ℝ) ^ i.val •
      frameTerm (D.alternating v) x (s i) (i.removeNth s) = 0 := by
  rw [← exterior_order order _ (frameTerm_perm _ x)]
  simp only [frameTerm,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  exact D.frame_closed v x d (s ∘ slotEquiv order)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.frameTerm_perm
#print axioms JSP1038.Direct.Directions.standard_closed
end
end UnitFrameExteriorOrder

-- TangentSplit
section UnitTangentSplit

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Triangle (firstLog secondLog derivativeAt velocity horizontal lowerMap lowerAt)

def diagonalPart (s : Space K) (v : InfinitePlace K) : ℂ :=
  if h : v.IsReal then s.2 (.inl ⟨v,h⟩) false
  else s.2 (.inr ⟨v,by simpa using h⟩) none

def crossPart (s : Space K) (v : InfinitePlace K) : ℂ :=
  if h : v.IsReal then 2 * s.2 (.inl ⟨v,h⟩) true
  else
    let p : Cv K := ⟨v,by simpa using h⟩
    s.2 (.inr p) (some false) + s.2 (.inr p) (some true)

def skewPart (s : Space K) (p : Cv K) : ℂ :=
  Complex.I * (s.2 (.inr p) (some false) - s.2 (.inr p) (some true))

def splitTangent (s : Space K) (f : ℂ → ℝ) : Triangle.Space w :=
  (0,fun v => -2 * f (diagonalPart s v),fun v => f (crossPart s v),fun p => f (skewPart s p))

theorem split_real (s : Space K) (f : ℂ → ℝ) (p : Rv K) :
    (tangent w (splitTangent w s f)).2 (.inl p) =
      fun b : Bool => if b then ((f (2 * s.2 (.inl p) true) : ℂ) / 2)
        else (f (s.2 (.inl p) false) : ℂ) := by
  change Tangent.row (horizontal w p.val (splitTangent w s f)) = _
  have h : ¬ p.val.IsComplex := by simpa using p.property
  funext b
  cases b <;> apply Complex.ext <;> simp [horizontal,derivativeAt,velocity,firstLog,secondLog,lowerMap,lowerAt,
    splitTangent,diagonalPart,crossPart,Tangent.row,p.property,h]
  ring

theorem split_complex (s : Space K) (f : ℂ → ℝ) (p : Cv K) :
    let z : ℂ := ⟨f (crossPart s p.val),f (skewPart s p)⟩
    (tangent w (splitTangent w s f)).2 (.inr p) =
      fun b : Option Bool => match b with
      | none => (f (s.2 (.inr p) none) : ℂ)
      | some false => star z / 2
      | some true => z / 2 := by
  change entries (horizontal w p.val (splitTangent w s f)) = _
  have h : ¬ p.val.IsReal := by simpa using p.property
  funext b
  rcases b with _|(_|_) <;> simp [horizontal,derivativeAt,velocity,firstLog,secondLog,lowerMap,lowerAt,
    splitTangent,diagonalPart,entries,p.property,h] <;> ring

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.split_real
#print axioms JSP1038.Direct.Directions.split_complex
end
end UnitTangentSplit

-- TangentRecovery
section UnitTangentRecovery

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

theorem split_recover (s : Space K) :
    (tangent w (splitTangent w s Complex.re) +
      Complex.I • tangent w (splitTangent w s Complex.im)).2 = s.2 := by
  funext p
  simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply]
  funext j
  change (tangent w (splitTangent w s Complex.re)).2 p j +
    Complex.I * (tangent w (splitTangent w s Complex.im)).2 p j = s.2 p j
  cases p with
  | inl p =>
    rw [split_real,split_real]
    change Bool at j
    cases j <;> apply Complex.ext <;> simp
  | inr p =>
    rw [split_complex,split_complex]
    have h : ¬ p.val.IsReal := by simpa using p.property
    change Option Bool at j
    rcases j with _|(_|_) <;> apply Complex.ext <;>
      simp [crossPart,h,skewPart] <;> ring

def splitArg (s : Space K) (b : Bool) : Triangle.Space w :=
  splitTangent w s (if b then Complex.im else Complex.re)

def splitCoeff (b : Bool) := if b then Complex.I else (1 : ℂ)

theorem split_sum (s : Space K) :
    (∑ b : Bool, splitCoeff b • tangent w (splitArg w s b)).2 = s.2 := by
  simpa [splitArg,splitCoeff,add_comm] using split_recover w s

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.split_recover
#print axioms JSP1038.Direct.Directions.split_sum
end
end UnitTangentRecovery

-- TangentDetection
section UnitTangentDetection

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem alternating_horizontal (v : W K ⊗[ℂ] (M.fin : Type)) (s t : Index K → Space K)
    (h : ∀ i, (s i).2 = (t i).2) (x : Gi K) :
    D.alternating v s x = D.alternating v t x := by
  rw [sum_eq,sum_eq]
  simp only [axesOf,h]

local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

theorem tangent_zero (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)
    (h : D.sample w v x = 0) (u : Index K → Triangle.Space w) :
    D.alternating v (fun i => tangent w (u i)) x = 0 := by
  have e : D.sample w v x (u ∘ order.symm) = 0 := by rw [h]; rfl
  simpa only [sample_apply, Function.comp_apply, Equiv.symm_apply_apply] using e

theorem sample_detects (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)
    (h : D.sample w v x = 0) (s : Index K → Space K) :
    D.alternating v s x = 0 := by
  let a (i : Index K) (b : Bool) := splitCoeff b • tangent w (splitArg w (s i) b)
  refine (D.alternating_horizontal v s (fun i => ∑ b, a i b)
    (fun i => (split_sum w (s i)).symm) x).trans ?_
  change (D.alternating v).toMultilinearMap (fun i => ∑ b, a i b) x = 0
  rw [MultilinearMap.map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [show (fun i => a i (r i)) = (fun i => splitCoeff (r i) •
      tangent w (splitArg w (s i) (r i))) from rfl, MultilinearMap.map_smul_univ,Pi.smul_apply]
  exact (congrArg (_ • ·) (D.tangent_zero w v x h (fun i => splitArg w (s i) (r i)))).trans
    (smul_zero _)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.sample_detects
end
end UnitTangentDetection

-- TangentOrigin
section UnitTangentOrigin

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1270000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Triangle (readAt archComplex)
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

variable (d : FromSeries M L)

def realizedSample (v : W K ⊗[ℂ] (M.fin : Type)) : Triangle.Family w (bottomDegree K) :=
  (D.sample_range w d v).choose

theorem read_realized (v : W K ⊗[ℂ] (M.fin : Type)) :
    readAt w (bottomDegree K) (D.realizedSample w d v) = D.sample w v :=
  (D.sample_range w d v).choose_spec

def triangularOrigin : Origin (archComplex w) M.bottomAction (bottomDegree K) where
  ev :=
    { toFun := D.realizedSample w d
      map_add' := by
        intro v u
        apply Triangle.faithful w (bottomDegree K)
        change readAt w _ (D.realizedSample w d (v+u)) = readAt w _
          (D.realizedSample w d v + D.realizedSample w d u)
        rw [Triangle.read_sum,D.read_realized,D.read_realized,D.read_realized]
        funext x
        apply ContinuousAlternatingMap.ext
        intro t
        exact congrFun (DFunLike.congr_fun (map_add D.atOne v u)
          (fun i => tangent w (t (order i)))) x
      map_smul' := by
        intro c v
        apply Triangle.faithful w (bottomDegree K)
        change readAt w _ (D.realizedSample w d (c • v)) = _
        refine Eq.trans ?_ (Triangle.read_scale w (bottomDegree K) c (D.realizedSample w d v)).symm
        rw [D.read_realized,D.read_realized]
        funext x
        apply ContinuousAlternatingMap.ext
        intro t
        exact congrFun (DFunLike.congr_fun (map_smul D.atOne c v)
          (fun i => tangent w (t (order i)))) x }
  rational := by
    intro γ v
    apply Triangle.faithful w (bottomDegree K)
    change readAt w _ (D.realizedSample w d _) =
      readAt w _ (((Triangle.coords w).rho _) γ (D.realizedSample w d v))
    funext x
    rw [Triangle.pull,D.read_realized,D.read_realized]
    apply ContinuousAlternatingMap.ext
    intro t
    exact D.form_pull γ v _ x

theorem evaluate_origin (U : Level K) (v : invariants M.bottomAction U) (y : Gf K) :
    readAt w (bottomDegree K) ((archComplex w).evaluate (bottomDegree K)
      ((D.triangularOrigin w d).form U v) y) = D.sample w (M.bottomAction y v.val) := by
  rw [Origin.eval]
  exact D.read_realized w d _

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.triangularOrigin
#print axioms JSP1038.Direct.Directions.evaluate_origin
end
end UnitTangentOrigin

-- TangentClosed
section UnitTangentClosed

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

variable (d : FromSeries M L)

theorem read_axis (v : W K ⊗[ℂ] (M.fin : Type)) (x : Gi K)
    (s : Fin (bottomDegree K) → Frame K) :
    Triangle.readAt w (bottomDegree K) (D.realizedSample w d v) x
      (fun i => Triangle.projectTangent w (frameAxis (s i))) =
    D.alternating v (frameVector ∘ (s ∘ order)) x := by
  rw [D.read_realized,D.sample_apply]
  exact D.alternating_horizontal v _ _ (fun i => tangent_axis w _) x

theorem origin_closed : Triangle.ClosedAtOrigin (D.triangularOrigin w d) := by
  intro v
  change (fun e => (Triangle.domain w).d _ (D.realizedSample w d v e)) = _
  apply funext
  apply Triangle.differential_zero w (Triangle.positive_dimension w)
    (D.realizedSample w d v) frameAxis (fun b => Triangle.self_adj (frameParam b))
    (frame_span w) frameCurve frame_zero frame_tag frame_jet
  intro x s
  simp only [D.read_axis]
  exact D.standard_closed d v x s

theorem level_closed (U : Level K) (v : invariants M.bottomAction U) :
    (Triangle.archComplex w).diff U ((D.triangularOrigin w d).form U v) = 0 :=
  Triangle.closed_level _ (D.origin_closed w d) v

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.read_axis
#print axioms JSP1038.Direct.Directions.origin_closed
#print axioms JSP1038.Direct.Directions.level_closed
end
end UnitTangentClosed

-- FrameRotation
section UnitFrameRotation

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model
open scoped Classical
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K]

def rotationArray (T : Space K → Space K) (i j : Frame K) : ℂ :=
  frameCoeff (T (frameVector i)) j

theorem rotate_expansion (f : Fields K) (T : Space K → Space K) (s : Index K → Frame K)
    (x : Gi K) :
    f (T ∘ (frameVector ∘ s)) x = ∑ t : Index K → Frame K,
      powers (Index K) (rotationArray T) s t * f (frameVector ∘ t) x := by
  let a (i : Index K) (b : Frame K) := rotationArray T (s i) b • frameVector b
  have eq : T ∘ (frameVector ∘ s) = fun i => ∑ b, a i b :=
    funext fun i => (frame_expand (T (frameVector (s i)))).symm
  change f.toMultilinearMap _ x = _
  rw [eq,MultilinearMap.map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [show (fun i => a i (t i)) =
      (fun i => rotationArray T (s i) (t i) • (frameVector ∘ t) i) from rfl,
    MultilinearMap.map_smul_univ,Pi.smul_apply]
  rfl

theorem density_rotation (f : Fields K) (T : Space K → Space K)
    (h : OrthoRows (rotationArray T)) (x y : Gi K)
    (p : ∀ s, f s y = f (T ∘ s) x) : density f y = density f x := by
  unfold density
  simp only [p,rotate_expansion]
  exact (h.powers (I := Index K)).parseval (fun t => f (frameVector ∘ t) x)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.density_rotation
end
end UnitFrameRotation

-- FrameKronecker
section UnitFrameKronecker

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
set_option maxHeartbeats 1750000

theorem split_component (p : Index K) (j : Noncentral p) :
    components p (axisVector p j) j = 1 ∧
    ∀ i : Noncentral p, i ≠ j → components p (axisVector p j) i = 0 := by
  cases p with
  | inl w =>
    change Bool at j
    constructor
    · exact Pi.single_eq_same _ _
    · intro i hi
      change Bool at i
      change (Pi.single j 1 : Bool → ℂ) i = 0
      change (i : Bool) ≠ (j : Bool) at hi
      simp [hi]
  | inr w =>
    change Fin 3 at j
    constructor
    · fin_cases j <;> norm_num [components,axisVector,ComplexVector.axis,entries,splitH,cross]
      rw [sub_mul,neg_mul,Complex.I_mul_I]
      norm_num
    · intro i hi
      change Fin 3 at i
      fin_cases i <;> fin_cases j <;> first | exact (hi rfl).elim | norm_num [components,axisVector,ComplexVector.axis,entries,splitH,cross]

theorem zero_component (p : Index K) (i : Noncentral p) : components p 0 i = 0 := by
  cases p with
  | inl w => rfl
  | inr w =>
    change Fin 3 at i
    change components (.inr w) (0 : Option Bool → ℂ) i = 0
    fin_cases i <;> simp [components]

theorem kronecker (b c : Frame K) : frameCoeff (frameVector b) c = if b = c then 1 else 0 := by
  obtain ⟨p,_ | i⟩ := b <;> obtain ⟨q,_ | j⟩ := c
  · by_cases e : p = q
    · subst q; simp [frameCoeff,frameVector]
    · simp [frameCoeff,frameVector,e,Ne.symm e]
  · by_cases e : p = q
    · subst q; simp [frameCoeff,frameVector,zero_component]
    · simp [frameCoeff,frameVector,zero_component,e]
  · by_cases e : p = q
    · subst q; simp [frameCoeff,frameVector]
    · simp [frameCoeff,frameVector,e]
  · by_cases e : p = q
    · subst q
      by_cases h : i = j
      · subst j; simp [frameCoeff,frameVector,(split_component p i).1]
      · simp [frameCoeff,frameVector,(split_component p i).2 j (Ne.symm h),h]
    · simp [frameCoeff,frameVector,zero_component,e]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.kronecker
end
end UnitFrameKronecker

-- FrameInner
section UnitFrameInner

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Matrix
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
set_option maxHeartbeats 2300000

def asMatrix : (p : Index K) → Part p → Mat
  | .inl _, v => plane v
  | .inr _, v => traceless v

theorem inner_part (p : Index K) (v w : Part p) :
    ∑ i : Noncentral p, components p v i * star (components p w i) =
    pairing (asMatrix p v) (asMatrix p w) := by
  cases p with
  | inl a =>
    change ∑ i : Bool, v i * star (w i) = pairing (plane v) (plane w)
    simp only [Fintype.sum_bool, pairing,trace_fin_two,mul_apply,Fin.sum_univ_two,
      conjTranspose_apply,plane,LinearMap.coe_mk,AddHom.coe_mk]
    simp
    ring
  | inr a =>
    change ∑ i : Fin 3, components (.inr a) v i * star (components (.inr a) w i) =
      pairing (traceless v) (traceless w)
    norm_num [components,pairing,trace_fin_two,mul_apply,Fin.sum_univ_three,Fin.sum_univ_two,
      conjTranspose_apply,traceless,Complex.star_def]
    ring_nf
    simp [Complex.I_sq,map_ofNat]
    ring

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.inner_part
end
end UnitFrameInner

-- MotionOrthogonal
section UnitMotionOrthogonal

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Tangent Adelic Matrix
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
set_option maxHeartbeats 2000000

theorem invariant_inner (g : Gi K) (h : atInfinity g)
    (T : Space K → Space K) (m : Motion g T) (v w : Space K) :
    ∑ b : Frame K, frameCoeff (T v) b * star (frameCoeff (T w) b) =
    ∑ b : Frame K, frameCoeff v b * star (frameCoeff w b) := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [frameCoeff,m.1,inner_part]
  apply congrArg (v.1 p * star (w.1 p) + ·)
  cases p with
  | inl a => exact pairing_transport g h a.val (m.2.1 v a) (m.2.1 w a)
  | inr a => exact pairing_transport g h a.val (m.2.2 v a) (m.2.2 w a)

theorem motion_rows (g : Gi K) (h : atInfinity g)
    (T : Space K → Space K) (m : Motion g T) : OrthoRows (rotationArray T) := by
  intro b c
  unfold rotationArray
  rw [invariant_inner g h T m]
  simp only [kronecker]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · by_cases e : b = c
    · subst c; simp
    · simp [e,Ne.symm e]
  · intro i _ n; simp [Ne.symm n]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.motion_rows
end
end UnitMotionOrthogonal

-- BasicCoefficients
section UnitBasicCoefficients

/-! A precise basic-form condition, in left trivialization. The scalar
center removed in the tangent space is a single common line. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Filter Topology
open scoped Classical TensorProduct
set_option maxHeartbeats 5200000
variable {K : Type} [Field K] [NumberField K]

def sameTangent (s t : Index K → Space K) : Prop :=
  ∀ i, (s i).2 = (t i).2 ∧ ∃ c : ℂ, ∀ j, (s i).1 j = (t i).1 j + c

structure BasicField (u : Fields K) : Prop where
  regular : ∀ s, germ (u s)
  horizontal : ∀ s t, sameTangent s t → u s = u t
  transform : ∀ b, atInfinity b → ∀ s x, u s (x*b) = u (move b ∘ s) x

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem basic (d : FromSeries M L) (v : W K ⊗[ℂ] (M.fin : Type)) : BasicField (D.atOne v) := by
  constructor
  · exact fun s => germ_of_smooth (D.smooth_form v s)
  · intro s t h
    funext x
    change D.alternating v s x = D.alternating v t x
    rw [sum_eq,sum_eq]
    apply Finset.sum_congr rfl
    intro σ _
    have e : axesOf (fun i => s (σ i)) = axesOf (fun i => t (σ i)) := by
      apply Prod.ext
      · funext i; exact congrFun (h (σ (.inl i))).1 (.inl i)
      · funext i; exact congrFun (h (σ (.inr i))).1 (.inr i)
    rw [e]
  · intro b hb s x
    obtain ⟨f,p,h⟩ := D.at_infinity d b hb
    rw [unique_move p]
    exact h v s x

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.basic
end
end UnitBasicCoefficients

-- BasicRepresentation
section UnitBasicRepresentation

/-! A concrete bottom-degree coefficient representation, independent of
any particular automorphic representation or elliptic curve. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Adelic.Sections
open scoped Classical TensorProduct
set_option maxHeartbeats 5800000
variable {K : Type} [Field K] [NumberField K]

def basicSpace (K : Type) [Field K] [NumberField K] : Submodule ℂ (Fields K) where
  carrier := {u | BasicField u}
  zero_mem' := ⟨fun _ => germ_const 0,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  add_mem' {u v} hu hv := by
    change BasicField u at hu
    change BasicField v at hv
    exact ⟨fun s => germ_add (hu.regular s) (hv.regular s),
      fun s t e => congrArg₂ (· + ·) (hu.horizontal s t e) (hv.horizontal s t e),
      fun b h s x => congrArg₂ (· + ·) (hu.transform b h s x) (hv.transform b h s x)⟩
  smul_mem' c u hu := by
    change BasicField u at hu
    exact ⟨fun s => germ_mul (germ_const c) (hu.regular s),
      fun s t e => congrArg (c • ·) (hu.horizontal s t e),
      fun b h s x => congrArg (c * ·) (hu.transform b h s x)⟩

def pre (a : Gi K) : Module.End ℂ (Gi K → ℂ) where
  toFun f x := f (a*x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def preBasic (a : Gi K) : Module.End ℂ (basicSpace K) where
  toFun u := ⟨(pre a).compAlternatingMap u.val,by
    have p : BasicField u.val := u.property
    refine ⟨fun s => germ_left (p.regular s) a,
      fun s t h => congrArg (pre a) (p.horizontal s t h),?_⟩
    intro b h s x
    change u.val s (a * (x*b)) = u.val (move b ∘ s) (a*x)
    rw [← mul_assoc,p.transform b h]⟩
  map_add' _ _ := by apply Subtype.ext; apply AlternatingMap.ext; intro s; rfl
  map_smul' _ _ := by apply Subtype.ext; apply AlternatingMap.ext; intro s; rfl

def basicAction (K : Type) [Field K] [NumberField K] :
    Representation ℂ (RationalGroup K) (basicSpace K) where
  toFun γ := preBasic (JSP1038.diagonal γ⁻¹).2
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply AlternatingMap.ext
    intro s
    funext x
    change f.val s ((JSP1038.diagonal (1 : RationalGroup K)⁻¹).2 * x) = f.val s x
    rw [inv_one,diag_one,Prod.snd_one,one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply AlternatingMap.ext
    intro s
    funext x
    change f.val s ((JSP1038.diagonal (g*h)⁻¹).2 * x) =
      f.val s ((JSP1038.diagonal h⁻¹).2 * ((JSP1038.diagonal g⁻¹).2 * x))
    rw [mul_inv_rev,diag_mul,Prod.snd_mul,mul_assoc]

abbrev basicRep (K : Type) [Field K] [NumberField K] : Sections.Mod K :=
  Rep.of (X := ↥(basicSpace K)) (basicAction K)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.basicSpace
#print axioms JSP1038.Direct.Directions.basicAction
end
end UnitBasicRepresentation

-- CurveCohomology
section UnitCurveCohomology

/-! Singular-cohomology conclusion for the same family as the arithmetic
correspondence. The outstanding analytic data are kept explicit. -/
noncomputable section
namespace JSP1038.Direct
open Matrix MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity (IsTate)
open LocalCorrespondence (IsLocalLanglandsData LF)
open Adelic Adelic.Sections FiniteTensor
set_option maxHeartbeats 8800000
variable {K : Type} [Field K] [NumberField K]

local instance {V : Type} [AddCommGroup V] [Module ℂ V] :
    AddCommGroup (TensorProduct ℂ (Realization.Model.W K) V) :=
  Module.addCommMonoidToAddCommGroup ℂ

def Analysis (E : Curve K) : Prop :=
  ∀ a ε r, IsLocalLanglandsData a ε r →
    ∀ (ψ : AutomorphicRepresentation.Fam K 2)
      (D : MainClauses.ArithmeticGeometry.Field.Factors K)
      (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model r π ψ)
      (L : Probe.Local M.infinity),
    AbelGeometry.IsEtaleModular ε r (abelian E) 1 ψ D →
    π.Cuspidal → π.Rec r ψ → ArchType ψ → Models M.c → FromSeries M L →
    ∃ (A : ArchComplex K) (C : FormCoordinates M L A),
      ∀ U, (actualTower (maximal K)).good U → Nonempty (Bounds U C.origin)

def Realized (E : Curve K) : Prop :=
    ∃ a ε rec, IsLocalLanglandsData a ε rec ∧
      ∃ (ψ : AutomorphicRepresentation.Fam K 2) (D : MainClauses.ArithmeticGeometry.Field.Factors K)
        (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model rec π ψ)
        (L : Probe.Local M.infinity),
        AbelGeometry.IsEtaleModular ε rec (abelian E) 1 ψ D ∧ π.Cuspidal ∧ π.Rec rec ψ ∧ ArchType ψ ∧ Models M.c ∧
        FromSeries M L ∧ Function.Injective (bottomMap M L) ∧
        LinearMap.range (bottomMap M L) ≤ π.V ∧
        Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
        Embeds M.factors.twisted.action (totalAction K) ∧
        Function.Injective M.realize ∧ LinearMap.range M.realize = π.V ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ),
          IsTate (abelian E) ρ ∧ IsIrreducible (dual ρ) ∧
          ∀ ι : PadicAlgCl ℓ ≃+* ℂ, Model.Matching ι (dual ρ) ψ ∧
            Place.IsCompatible rec ι (dual ρ) ψ ∧
            ∀ v, (∃ V, Place.IsWeilDeligneAt (dual ρ) v V) ∧
              ∀ V, Place.IsWeilDeligneAt (dual ρ) v V →
                let σ := LocalParameter.halfTwist (M.c.fin v)
                ∃ B : GL (Fin 2) ℂ,
                  (rec _ 2 σ).N * B.val = B.val * V.N.map ι.toRingHom ∧
                  ∀ w, (rec _ 2 σ).ρ w * B.val =
                    B.val * (LF.nrm (1/2) w • (V.ρ w).map ι.toRingHom)

theorem realized_of_bottom (E : Curve K) (b : Bottom E) (geo : Analysis E) :
    Realized E := by
  obtain ⟨a,ε,r,l,ψ,D,π,M,L,m,c,h,ht,hm,d,inj,ran,i,p,all⟩ := b
  obtain ⟨A,C,q⟩ := geo a ε r l ψ D π M L m c h ht hm d
  obtain ⟨low,total⟩ := C.embeds (fun U hu => Classical.choice (q U hu))
  exact ⟨a,ε,r,l,ψ,D,π,M,L,m,c,h,ht,hm,d,inj,ran,low,total,i,p,all⟩

theorem realized_of_inputs
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (E : Curve K) (he : integralEnd E) (geo : Analysis E) : Realized E :=
  realized_of_bottom E (bottom_of_two modular compat E he) geo

end JSP1038.Direct
#print axioms JSP1038.Direct.realized_of_inputs
end
end UnitCurveCohomology

-- FieldPullback
section UnitFieldPullback

/-! Reduce to membership of the computed alternating field in the image
of pullback of archimedean forms. The level realization is then forced. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Adelic.Sections FiniteTensor
open scoped Classical TensorProduct
set_option maxHeartbeats 7800000
variable {K : Type} [Field K] [NumberField K]
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

structure Pullback (A : ArchComplex K) where
  read : (A.X (bottomDegree K) : Type) →ₗ[ℂ] Fields K
  inj : Function.Injective read
  left : ∀ γ v s x, read ((A.X (bottomDegree K)).ρ γ v) s x =
    read v s ((JSP1038.diagonal γ⁻¹).2 * x)
  contains : LinearMap.range D.atOne ≤ LinearMap.range read

namespace Pullback
variable {D} {A : ArchComplex K} (P : D.Pullback A)

def origin : Origin A M.bottomAction (bottomDegree K) :=
  let e := LinearEquiv.ofInjective P.read P.inj
  let F := e.symm.toLinearMap.comp (D.atOne.codRestrict _ (fun v => P.contains ⟨v,rfl⟩))
  have recover (v) : P.read (F v) = D.atOne v := congrArg Subtype.val
    (e.apply_symm_apply ⟨D.atOne v,P.contains ⟨v,rfl⟩⟩)
  { ev := F
    rational := by
      intro γ v
      apply P.inj
      apply AlternatingMap.ext
      intro s
      funext x
      rw [P.left,recover,recover]
      exact D.form_pull γ v s x }

theorem lift_eval (v : W K ⊗[ℂ] (M.fin : Type)) :
    P.read (P.origin.ev v) = D.atOne v := by
  let e := LinearEquiv.ofInjective P.read P.inj
  exact congrArg Subtype.val (e.apply_symm_apply ⟨D.atOne v,P.contains ⟨v,rfl⟩⟩)

theorem at_level (U : Level K) (x : invariants M.bottomAction U) (y : Gf K) :
    P.read (A.evaluate (bottomDegree K) (P.origin.form U x) y) = D.field x.val y := by
  rw [Origin.eval,P.lift_eval]
  rfl

theorem embeds (b : ∀ U, (actualTower (maximal K)).good U → Bounds U P.origin) :
    Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds M.factors.twisted.action (totalAction K) := by
  apply of_bounds M.factors P.origin _ b
  intro v hv
  apply D.separates_form
  intro g
  change D.atOne _ = _
  exact (P.lift_eval _).symm.trans ((congrArg P.read (hv g)).trans (map_zero _))

end Pullback
end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.Pullback.at_level
#print axioms JSP1038.Direct.Directions.Pullback.embeds
end
end UnitFieldPullback

-- BasicGluing
section UnitBasicGluing

/-! The bottom-degree chart and pullback follow from identification with
basic coefficients and a scalar cutoff smooth on each finite slice. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Adelic.Sections Adelic.Sections.ArchComplex
open Filter Topology
open scoped Classical TensorProduct
set_option maxHeartbeats 5600000
variable {K : Type} [Field K] [NumberField K] {U : Level K} {A : ArchComplex K}

abbrev PointField (K : Type) [Field K] [NumberField K] :=
  (Space K) [⋀^Index K]→ₗ[ℂ] ℂ

def pointwise : Fields K →ₗ[ℂ] (Gi K → PointField K) where
  toFun f x := (LinearMap.proj x).compAlternatingMap f
  map_add' _ _ := by funext x; apply AlternatingMap.ext; intro s; rfl
  map_smul' _ _ := by funext x; apply AlternatingMap.ext; intro s; rfl

theorem pointwise_inj : Function.Injective (pointwise (K := K)) := by
  intro f g e
  apply AlternatingMap.ext
  intro s
  funext x
  exact congrArg (fun t : PointField K => t s) (congrFun e x)

def joinPoints (f : Gi K → PointField K) : Fields K :=
  AlternatingMap.pi (N := fun _ : Gi K => ℂ) f

theorem basic_glue (U : Level K) (f : Gi K → PointField K)
    (h : ∀ x, ∃ u : Fields K, BasicField u ∧
      ∀ᶠ y in 𝓝 x, ∀ b : Gi K, atInfinity b → pointwise u (y*b) = f (y*b)) :
    BasicField (joinPoints f) := by
  have one : atInfinity (1 : Gi K) := (rightGroup U).one_mem.2
  constructor
  · intro s x
    obtain ⟨u,p,e⟩ := h x
    obtain ⟨v,q,j⟩ := p.regular s x
    refine ⟨v,q,?_⟩
    filter_upwards [j,e] with y a b
    have z := b 1 one
    rw [mul_one] at z
    exact a.trans (congrArg (fun t : PointField K => t s) z)
  · intro s t hs
    funext x
    obtain ⟨u,p,e⟩ := h x
    have z := e.self_of_nhds 1 one
    rw [mul_one] at z
    change f x s = f x t
    rw [← z]
    exact congrFun (p.horizontal s t hs) x
  · intro b hb s x
    obtain ⟨u,p,e⟩ := h x
    have z := e.self_of_nhds 1 one
    rw [mul_one] at z
    change f (x*b) s = f x (move b ∘ s)
    rw [← e.self_of_nhds b hb,← z]
    exact p.transform b hb s x

theorem basic_scale (w : Cutoff U) (a : Gf K)
    (hw : germ (fun x => w.w (Adelic.mk U (a,x)))) {u : Fields K} (p : BasicField u) :
    BasicField (joinPoints (fun x => w.w (Adelic.mk U (a,x)) • pointwise u x)) := by
  constructor
  · intro s
    exact germ_mul hw (p.regular s)
  · intro s t h
    funext x
    exact congrArg (w.w (Adelic.mk U (a,x)) * ·) (congrFun (p.horizontal s t h) x)
  · intro b hb s x
    have e : Adelic.mk U (a,x*b) = Adelic.mk U (a,x) := by
      symm
      apply Quot.sound
      exact ⟨(1,b),U.val.one_mem,hb,by simp⟩
    change w.w (Adelic.mk U (a,x*b)) * u s (x*b) = w.w (Adelic.mk U (a,x)) * u (move b ∘ s) x
    rw [e,p.transform b hb]

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.basic_glue
#print axioms JSP1038.Direct.Directions.basic_scale
end
end UnitBasicGluing

-- BasicReading
section UnitBasicReading

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Adelic.Sections Adelic.Sections.ArchComplex
open Filter Topology
open scoped Classical TensorProduct
set_option maxHeartbeats 5400000
variable {K : Type} [Field K] [NumberField K] {U : Level K} {A : ArchComplex K}

structure Reading (A : ArchComplex K) where
  read : (A.X (bottomDegree K) : Type) →ₗ[ℂ] Fields K
  inj : Function.Injective read
  left : ∀ γ v s x, read ((A.X (bottomDegree K)).ρ γ v) s x =
    read v s ((JSP1038.diagonal γ⁻¹).2 * x)
  image : ∀ f, f ∈ LinearMap.range read ↔ BasicField f

namespace Reading
variable (R : Reading A)

theorem regular (v : A.X (bottomDegree K)) : BasicField (R.read v) :=
  (R.image _).mp ⟨v,rfl⟩

def chart (w : Cutoff U) (hw : ∀ a : Gf K, germ (fun x => w.w (Adelic.mk U (a,x)))) :
    SliceChart A U (bottomDegree K) w where
  B := PointField K
  read := pointwise.comp R.read
  faithful := pointwise_inj.comp R.inj
  pull γ v x := by
    apply AlternatingMap.ext
    intro s
    exact R.left γ v s x
  glue f h := by
    have p : BasicField (joinPoints f) := by
      apply basic_glue U
      intro x
      obtain ⟨v,hv⟩ := h x
      exact ⟨R.read v,R.regular v,hv⟩
    obtain ⟨v,e⟩ := (R.image _).mpr p
    refine ⟨v,?_⟩
    rw [LinearMap.comp_apply,e]
    funext y
    apply AlternatingMap.ext
    intro s
    rfl
  scale a v := by
    obtain ⟨u,e⟩ := (R.image _).mpr (basic_scale w a (hw a) (R.regular v))
    refine ⟨u,fun x => ?_⟩
    rw [LinearMap.comp_apply,e]
    apply AlternatingMap.ext
    intro s
    rfl

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def pullback (d : FromSeries M L) : D.Pullback A where
  read := R.read
  inj := R.inj
  left := R.left
  contains := by
    rintro _ ⟨v,rfl⟩
    exact (R.image _).mpr (D.basic d v)

end Reading
end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.Reading.chart
#print axioms JSP1038.Direct.Directions.Reading.pullback
end
end UnitBasicReading

-- BasicComparison
section UnitBasicComparison

noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Adelic.Sections Adelic.Sections.ArchComplex CategoryTheory
open scoped Classical TensorProduct
set_option maxHeartbeats 5300000
variable {K : Type} [Field K] [NumberField K] {A : ArchComplex K}
variable (i : A.X (bottomDegree K) ≅ basicRep K)

def reading : Reading A where
  read := (basicSpace K).subtype.comp i.hom.hom.toLinearMap
  inj := by
    intro v u e
    have h : i.hom.hom v = i.hom.hom u := Subtype.ext e
    have b := congrArg i.inv.hom h
    change (i.hom ≫ i.inv).hom v = (i.hom ≫ i.inv).hom u at b
    rw [i.hom_inv_id] at b
    exact b
  left γ v s x := by
    change (i.hom.hom ((A.X (bottomDegree K)).ρ γ v)).val s x = _
    rw [Rep.hom_comm_apply]
    rfl
  image f := by
    constructor
    · rintro ⟨v,rfl⟩
      exact (i.hom.hom v).property
    · intro h
      let u : basicRep K := ⟨f,h⟩
      refine ⟨i.inv.hom u,?_⟩
      change ((i.inv ≫ i.hom).hom u).val = f
      rw [i.inv_hom_id]
      rfl

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.reading
end
end UnitBasicComparison

-- SliceResolution
section UnitSliceResolution

/-! A route to the existing de Rham comparison which uses slice charts.
The bottom-degree chart and the inclusion of cusp coefficients are consequences
of a single identification of representations, independent of the level. -/
noncomputable section
namespace JSP1038.Direct.Directions
open Realization.Model Adelic Adelic.Sections Adelic.Sections.ArchComplex CategoryTheory FiniteTensor
open scoped Classical TensorProduct
set_option maxHeartbeats 6500000
variable {K : Type} [Field K] [NumberField K] {A : ArchComplex K} {U : Level K}

structure Atlas (A : ArchComplex K) (U : Level K) where
  truncation : A.Truncation U
  w : Cutoff U
  smooth : ∀ a : Gf K, germ (fun x => w.w (Adelic.mk U (a,x)))
  other : ∀ k, k ≠ bottomDegree K → SliceChart A U k w

variable (i : A.X (bottomDegree K) ≅ basicRep K)

def Atlas.charts (P : Atlas A U) : A.Charts U :=
  of_slices P.truncation P.w fun k => by
    by_cases h : k = bottomDegree K
    · subst k; exact (reading i).chart P.w P.smooth
    · exact P.other k h

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (d : FromSeries M L)
def basicOrigin : Origin A M.bottomAction (bottomDegree K) :=
  ((reading i).pullback D d).origin

structure SliceDescent (U : Level K) (B : Good U) where
  atlas : Atlas A U
  data : Descent ((atlas.charts i).forms B) M.bottomAction (bottomDegree K)
  identity : ∀ x, data.eval (data.tensor x) = (basicOrigin i D d).form U x

local instance : AddCommGroup
    ((Tangent.arch K).W ⊗[ℂ] (Flath.restricted M.factors.twisted.ref : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem slice_embeds
    (P : ∀ U h, SliceDescent i D d U (baseGood (maximal K) U h)) :
    Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds M.factors.twisted.action (totalAction K) :=
  M.factors.of_twisted_forms (basicOrigin i D d)
    (fun U h => ⟨(P U h).atlas.charts i,(P U h).data,(P U h).identity⟩)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.basicOrigin
#print axioms JSP1038.Direct.Directions.slice_embeds
end
end UnitSliceResolution

-- FrameLevel
section UnitFrameLevel

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 5500000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


open Adelic Adelic.Sections CategoryTheory
variable {A : ArchComplex K} {U : Level K}
variable (i : A.X (bottomDegree K) ≅ basicRep K)

def localField (f : A.Total U) (y : Gf K) : Fields K :=
  (reading i).read (A.evaluate (bottomDegree K) f y)

structure FrameEquations (f : Fields K) : Prop where
  closed : ∀ x s, exteriorFrame f x s = 0
  trace : ∀ x p j s, traceFrame f x p j s = 0

theorem detect_density (f : A.Total U) (hf : f ∈ A.degree U (bottomDegree K))
    (z : ∀ y x, density (localField i f y) x = 0) : f = 0 := by
  apply A.eval_inj hf (Submodule.zero_mem _)
  intro y
  apply (reading i).inj
  change localField i f y = (reading i).read 0
  rw [map_zero]
  apply AlternatingMap.ext
  intro s
  funext x
  exact (density_zero _ _).mp (z y x) s

variable (d : FromSeries M L) (v : invariants M.bottomAction U)

theorem local_value (y : Gf K) :
    localField i ((basicOrigin i D d).form U v) y = D.field v.val y :=
  ((reading i).pullback D d).at_level U v y

theorem equations_at_level (y : Gf K) :
    FrameEquations (localField i ((basicOrigin i D d).form U v) y) := by
  rw [local_value]
  exact ⟨fun x s => D.frame_closed (M.bottomAction y v.val) x d s,
    fun x p j s => D.trace_zero (M.bottomAction y v.val) x d p j s⟩

theorem density_at_level (y : Gf K) :
    Continuous (density (localField i ((basicOrigin i D d).form U v) y)) := by
  rw [local_value]
  exact density_continuous _ (D.smooth_group v.val y)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.detect_density
#print axioms JSP1038.Direct.Directions.equations_at_level
#print axioms JSP1038.Direct.Directions.density_at_level
end
end UnitFrameLevel

-- QuotientMass
section UnitQuotientMass

noncomputable section
namespace JSP1038.Direct.Directions
open PiTensorProduct Filter Matrix Realization.Model AutomorphicRepresentation
open MainClauses.ArithmeticGeometry.FlathDecomposition
open scoped Classical TensorProduct
set_option maxHeartbeats 980000
variable {K : Type} [Field K] [NumberField K] {r : LocalCorrespondence.Rec}
variable {π : Rep K 2} {ψ : Fam K 2} {M : Realization.Model r π ψ}
variable {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


open Adelic Adelic.Sections CategoryTheory
variable (d : FromSeries M L) (U : Level K) (v : invariants M.bottomAction U)

include d in
theorem density_infinity (y : Gf K) (x g : Gi K) (h : atInfinity g) :
    density (D.field v.val y) (x*g) = density (D.field v.val y) x := by
  obtain ⟨T,m,p⟩ := D.at_infinity d g h
  exact density_rotation _ T (motion_rows g h T m) _ _ (fun s => p (M.bottomAction y v.val) s x)

include d in
theorem density_same (a b : G K) (h : ident U a b) :
    density (D.field v.val a.1) a.2 = density (D.field v.val b.1) b.2 := by
  obtain ⟨γ,c,hc,hi,rfl⟩ := h
  rw [Prod.fst_mul,Prod.snd_mul,D.right_level U v _ _ hc,D.density_infinity d U v _ _ _ hi,
    Prod.fst_mul,Prod.snd_mul]
  unfold density
  exact Finset.sum_congr rfl fun _ _ => by rw [D.left_rational]

def mass : Y U → ℝ :=
  Quot.lift (fun a : G K => density (D.field v.val a.1) a.2) (D.density_same d U v)

theorem mass_nonneg (x : Y U) : 0 ≤ D.mass d U v x := by
  induction x using Quot.inductionOn with
  | h a => exact density_nonneg (D.field v.val a.1) a.2

theorem mass_continuous : Continuous (D.mass d U v) := by
  let F : G K → ℝ := fun a => density (D.field v.val a.1) a.2
  have h (y : Gf K) : Continuous (fun x => F (y,x)) :=
    density_continuous (D.field v.val y) (D.smooth_group v.val y)
  have p (y g : Gf K) (hg : g ∈ U.val) (x : Gi K) : F (y*g,x) = F (y,x) :=
    congrArg (fun f => density f x) (D.right_level U v y g hg)
  exact continuous_quot_lift (D.density_same d U v) (continuous_slices U F h p)

theorem mass_detects {A : ArchComplex K} (i : A.X (bottomDegree K) ≅ basicRep K)
    (h : ∀ x, D.mass d U v x = 0) : (basicOrigin i D d).form U v = 0 := by
  apply detect_density i _ ((basicOrigin i D d).degree U v)
  intro y x
  rw [local_value]
  exact h (point U (y,x))

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.mass_nonneg
#print axioms JSP1038.Direct.Directions.mass_continuous
#print axioms JSP1038.Direct.Directions.mass_detects
end
end UnitQuotientMass

-- AdjointLevel
section UnitAdjointLevel

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Triangle (values archComplex Family)
variable {n : ℕ} {U : Level K}

def path (x : G K) (b : Frame K) (t : ℝ) : G K :=
  (x.1,moveAt x.2 b t)

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


variable (v : invariants M.bottomAction U)

def pairAt (ι : Index K ≃ Fin n) (u : (archComplex w).Total U) (x : G K) : ℂ :=
  pair w ι (D.field v.val x.1) ((archComplex w).evaluate n u x.1) x.2

def productAt (ι : Index K ≃ Fin (n+1)) (u : (archComplex w).Total U)
    (s : Fin (n+1) → Frame K) (i : Fin (n+1)) (x : G K) : ℂ :=
  flowProduct w ι (D.field v.val x.1) ((archComplex w).evaluate n u x.1) s i x.2

variable (d : FromSeries M L)

include d in
theorem pairAt_d (ι : Index K ≃ Fin (n+1)) (u : (archComplex w).Total U) :
    D.pairAt w v ι ((archComplex w).diff U u) =
      ∑ i : Fin (n+1), (-1 : ℝ)^i.val • ∑ s : Fin (n+1) → Frame K,
        fun x => Adjoint.D path (D.productAt w v ι u s i) x (s i) := by
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply]
  exact D.pair_d w ι d (M.bottomAction x.1 v.val)
    ((archComplex w).evaluate n u x.1) x.2


theorem pairAt_origin (x : G K) :
    D.pairAt w v order ((D.triangularOrigin w d).form U v) x =
      (D.mass d U v (point U x) : ℂ) := by
  rw [pairAt,(D.triangularOrigin w d).eval]
  apply pair_self
  exact fun s => D.read_axis w d _ _ s

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.pairAt_d
#print axioms JSP1038.Direct.Directions.pairAt_origin
end
end UnitAdjointLevel

-- DecayFields
section UnitDecayFields

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Decay (rapidOn)
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (v : W K ⊗[ℂ] (M.fin : Type)) (y : Gf K) (s : Index K → Space K)

theorem field_member :
    ∃ φ ∈ π.V, D.field v y s = Decay.coefficient φ := by
  let u := TensorProduct.map (D.along (exterior s))
    (LinearMap.id : (M.fin : Type) →ₗ[ℂ] M.fin) (M.bottomAction y v)
  exact ⟨M.realize u,by rw [← M.range]; exact ⟨u,rfl⟩,rfl⟩

variable {C : ℝ}

theorem field_decay (h : 0 < C) : rapidOn C (D.field v y s) := by
  obtain ⟨φ,a,e⟩ := D.field_member v y s
  rw [e]
  exact Decay.rapid_slice M.cusp a h

theorem field_derivative (p : Index K) (j : Noncentral p) :
    ∃ φ ∈ π.V, ∀ x : Gi K, HasDerivAt
      (fun t => D.field v y s (moveAt x ⟨p,some j⟩ t)) (Decay.coefficient φ x) 0 := by
  obtain ⟨φ,a,e⟩ := D.field_member v y s
  rw [e]
  cases p with
  | inl u => exact Decay.diff_real a u j
  | inr u => exact Decay.diff_complex a u j

theorem field_deriv_decay (p : Index K) (j : Noncentral p) (h : 0 < C) :
    Continuous (fun x => Adjoint.D moveAt (D.field v y s) x ⟨p,some j⟩) ∧
    rapidOn C (fun x => Adjoint.D moveAt (D.field v y s) x ⟨p,some j⟩) := by
  obtain ⟨φ,a,e⟩ := D.field_derivative v y s p j
  rw [show (fun x => Adjoint.D moveAt (D.field v y s) x ⟨p,some j⟩) =
    Decay.coefficient φ from funext fun x => (e x).deriv]
  exact ⟨continuous_scalar (smooth_aut (π.aut _ a)),Decay.rapid_slice M.cusp a h⟩

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.field_member
#print axioms JSP1038.Direct.Directions.field_decay
#print axioms JSP1038.Direct.Directions.field_derivative
#print axioms JSP1038.Direct.Directions.field_deriv_decay
end
end UnitDecayFields

-- AdjointCurrent
section UnitAdjointCurrent

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat
open Triangle (archComplex)
variable {n : ℕ} {U : Level K}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


variable (v : invariants M.bottomAction U)
variable (ι : Index K ≃ Fin (n+1)) (u : (archComplex w).Total U)
variable (s : Fin (n+1) → Frame K) (i : Fin (n+1))

theorem product_left : Fiber.Left (D.productAt w v ι u s i) := by
  intro γ x
  unfold productAt flowProduct Adjoint.current tests
  rw [Triangle.values_left]
  rw [Prod.fst_mul,Prod.snd_mul,D.left_rational]

theorem product_central (p : Index K) (h : s i = ⟨p,none⟩) (x : G K) :
    D.productAt w v ι u s i x = 0 := by
  let t := frameVector ∘ (s ∘ ι)
  let a : Index K → Space K := fun j => (0,(t j).2)
  have e : a (ι.symm i) = 0 := by simp [a,t,h,frameVector]
  have z : D.field v.val x.1 t x.2 = 0 := by
    refine (D.alternating_horizontal (M.bottomAction x.1 v.val) t a (fun _ => rfl) x.2).trans ?_
    rw [AlternatingMap.map_coord_zero _ (ι.symm i) e]
    rfl
  unfold productAt flowProduct Adjoint.current tests
  rw [show D.field v.val x.1 (frameVector ∘ (s ∘ ι)) x.2 = 0 from z,map_zero,zero_mul]

theorem product_diff (d : FromSeries M L) (x : G K) (b : Frame K) :
    DifferentiableAt ℝ (fun r => D.productAt w v ι u s i (path x b r)) 0 := by
  have a := D.test_diff ι d (M.bottomAction x.1 v.val) x.2 s b
  have c := Triangle.values_jet w ((archComplex w).evaluate n u x.1)
    frameAxis frameCurve frame_zero frame_tag frame_jet x.2 (i.removeNth s) b
  exact a.star.mul c.differentiableAt

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.product_left
#print axioms JSP1038.Direct.Directions.product_central
#print axioms JSP1038.Direct.Directions.product_diff
end
end UnitAdjointCurrent

-- DecayTerm
section UnitDecayTerm

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1050000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Siegel
open Triangle (archComplex values)
open scoped ComplexConjugate
variable {n : ℕ} {U : Level K}

local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

theorem values_scalar (u : Triangle.Family w n) (s : Fin n → Frame K)
    (x z : Gi K) (h : scalarAt z) :
    values w u frameAxis s (x*z) = values w u frameAxis s x := by
  have e : Triangle.forward w (x*z) = Triangle.forward w x := by
    unfold Triangle.forward Triangle.push
    rw [Triangle.act_mul,h.action,Function.comp_id]
  obtain ⟨p,q⟩ := Triangle.same_pos w x z h.inf
  change (u (Triangle.tag (x*z))).val (Triangle.position w (x*z))
    (fun i => Triangle.forward w (x*z) (Triangle.projectTangent w (frameAxis (s i)))) = _
  rw [p,q,e]
  rfl

variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (v : invariants M.bottomAction U) (a : Index K → Space K)
  (u : (archComplex w).Total U) (s : Fin n → Frame K)

def term (x : G K) :=
  conj (D.field v.val x.1 a x.2) *
    values w ((archComplex w).evaluate n u x.1) frameAxis s x.2

theorem field_scalar (d : FromSeries M L) (y : Gf K) (x z : Gi K) (h : scalarAt z) :
    D.field v.val y a (x*z) = D.field v.val y a x := by
  obtain ⟨f,m,k⟩ := D.at_infinity d z h.inf
  have i : f = id := (unique_move m).symm.trans
    (unique_move (scalar_motion z (fun w => ⟨_,h.choose_spec.2 w⟩)))
  subst f
  exact k (M.bottomAction y v.val) a x

theorem term_stable (d : FromSeries M L) : Stable U (D.term w v a u s) := by
  refine ⟨fun γ x => ?_,fun y z h x => ?_,fun y x z h => ?_⟩
  · unfold term
    rw [Triangle.values_left,Prod.fst_mul,Prod.snd_mul,D.left_rational]
  · have k : D.field v.val z = D.field v.val y := by
      simpa only [mul_inv_cancel_left] using D.right_level U v y _ h
    have e : (archComplex w).evaluate n u y = (archComplex w).evaluate n u z :=
      (u n).val.property y z h
    simp only [term,k,e]
  · simp only [term,D.field_scalar v a d _ _ _ h]
    exact congrArg (_ * ·) (values_scalar w _ s x z h)

theorem term_deriv_stable (d : FromSeries M L) (b : Frame K) :
    Stable U (fun x => Adjoint.D path (D.term w v a u s) x b) := by
  have k := D.term_stable w v a u s d
  refine ⟨fun γ x => ?_,fun y z h x => ?_,fun y x z h => ?_⟩ <;>
    apply congrArg (fun f : ℝ → ℂ => deriv f 0) <;> funext t
  · rw [show path (JSP1038.diagonal γ * x) b t =
      JSP1038.diagonal γ * path x b t from Prod.ext rfl (mul_assoc _ _ _),k.1]
  · exact k.2.1 y z h _
  · change D.term w v a u s (y,x*z*frameCurve b t) = _
    rw [mul_assoc,h.comm,← mul_assoc]
    exact k.2.2 _ _ _ h

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.values_scalar
#print axioms JSP1038.Direct.Directions.field_scalar
#print axioms JSP1038.Direct.Directions.term_stable
#print axioms JSP1038.Direct.Directions.term_deriv_stable
end
end UnitDecayTerm

-- DecayControl
section UnitDecayControl

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1550000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Siegel JSP1038.Fiber
open Triangle (archComplex values)
open scoped ComplexConjugate
variable {n : ℕ} {U : Level K}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (v : invariants M.bottomAction U) (d : FromSeries M L) (a : Index K → Space K)
  (s : Fin n → Frame K) (S : EndData U)

def read (w : InfinitePlace K) (s : Fin n → Frame K)
    (u : (archComplex w).Total U) (y : Gf K) :=
  values w ((archComplex w).evaluate n u y) frameAxis s

include d in
theorem term_bound {A : Type} (f : A → (archComplex w).Total U)
    (h : ∀ y, moderate S y (fun i => read w s (f i) y)) :
    ∃ C : ℝ, ∀ i x, ‖D.term w v a (f i) s x‖ ≤ C := by
  apply bound_global S _ (fun i => D.term_stable w v a (f i) s d)
  exact fun y => rapid_mul (D.field_decay v.val y a (enlarged_pos S.pos)) (h y)

variable (u : (archComplex w).Total U) (p : Index K) (j : Noncentral p)

theorem term_rule (y : Gf K) (x : Gi K) :
    Adjoint.D path (D.term w v a u s) (y,x) ⟨p,some j⟩ =
      conj (Adjoint.D moveAt (D.field v.val y a) x ⟨p,some j⟩) * read w s u y x +
      conj (D.field v.val y a x) * Adjoint.D moveAt (read w s u y) x ⟨p,some j⟩ := by
  let b : Frame K := ⟨p,some j⟩
  obtain ⟨φ,_,k⟩ := D.field_derivative v.val y a p j
  have q : DifferentiableAt ℝ (fun t => read w s u y (moveAt x b t)) 0 :=
    (Triangle.values_jet w ((archComplex w).evaluate n u y) frameAxis
      frameCurve frame_zero frame_tag frame_jet x s b).differentiableAt
  have e : moveAt x b 0 = x := by rw [moveAt,frame_zero,mul_one]
  have h := ((k x).differentiableAt.hasDerivAt.star.mul q.hasDerivAt).deriv
  simp only [show moveAt x ⟨p,some j⟩ 0 = x from e,e] at h
  exact h

def regularRead (S : EndData U) (u : (archComplex w).Total U)
    (s : Fin n → Frame K) (b : Frame K) :=
  ∀ y, Continuous (read w s u y) ∧
    Continuous (fun x => Adjoint.D moveAt (read w s u y) x b) ∧
    moderate S y (fun _ : Unit => read w s u y) ∧
    moderate S y (fun _ : Unit => fun x => Adjoint.D moveAt (read w s u y) x b)

include d in
theorem term_control (h : regularRead w S u s ⟨p,some j⟩) :
    controlled (D.term w v a u s) ∧
    controlled (fun x => Adjoint.D path (D.term w v a u s) x ⟨p,some j⟩) := by
  have l := D.term_stable w v a u s d
  have m := D.term_deriv_stable w v a u s d ⟨p,some j⟩
  obtain ⟨C,c⟩ := D.term_bound w v d a s S (fun _ : Unit => u) (fun y => (h y).2.2.1)
  refine ⟨⟨l.continuous ?_,C,c ()⟩,m.continuous ?_,?_⟩
  · exact fun y => Triangle.star_product (continuous_scalar (D.smooth_group v.val y a)) (h y).1
  · intro y
    simp only [D.term_rule w v a s u p j]
    exact Triangle.complex_sum (Triangle.star_product (D.field_deriv_decay v.val y a p j one_pos).1 (h y).1)
      (Triangle.star_product (continuous_scalar (D.smooth_group v.val y a)) (h y).2.1)
  · suffices ∃ B : ℝ, ∀ _ : Unit, ∀ x,
        ‖Adjoint.D path (D.term w v a u s) x ⟨p,some j⟩‖ ≤ B by
      exact ⟨this.choose,this.choose_spec ()⟩
    apply bound_global S _ (fun _ => m)
    intro y
    have r := enlarged_pos S.pos
    obtain ⟨B,b⟩ := rapid_mul (S := S) (y := y)
      (g := fun _ : Unit => read w s u y) (D.field_deriv_decay v.val y a p j r).2 (h y).2.2.1
    obtain ⟨F,f⟩ := rapid_mul (S := S) (y := y)
      (g := fun _ : Unit => fun x => Adjoint.D moveAt (read w s u y) x ⟨p,some j⟩)
      (D.field_decay v.val y a r) (h y).2.2.2
    refine ⟨B+F,fun _ x t g => ?_⟩
    rw [D.term_rule]
    exact (norm_add_le _ _).trans (add_le_add (b () x t g) (f () x t g))

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.term_bound
#print axioms JSP1038.Direct.Directions.term_rule
#print axioms JSP1038.Direct.Directions.term_control
end
end UnitDecayControl

-- AdjointStep
section UnitAdjointStep

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat
open Triangle (raw raw_mul)

def step (p : Index K) (i : Noncentral p) (t : ℝ) : G K :=
  (1,frameCurve ⟨p,some i⟩ t)

theorem step_zero (p : Index K) (i : Noncentral p) : step p i 0 = 1 := by
  rw [step,frame_zero]; rfl

theorem step_special (p : Index K) (i : Noncentral p) (t : ℝ) :
    Fiber.Special (step p i t) := by
  apply Fiber.special_arch
  intro v
  change (raw (frameCurve ⟨p,some i⟩ t) v).det = 1
  rw [eval_frame]
  split
  · cases p <;> exact ComplexVector.path_det _ _
  exact Matrix.det_one

theorem axis_add (i : Fin 3) (t u : ℝ) :
    axisPath (some i) (t+u) = axisPath (some i) t * axisPath (some i) u :=
  Fiber.complex_flow (ComplexVector.axis i) t u

theorem step_add (p : Index K) (i : Noncentral p) (t u : ℝ) :
    step p i (t+u) = step p i t * step p i u := by
  apply Prod.ext (one_mul (1 : Gf K)).symm
  funext v
  apply Units.ext
  apply Matrix.ext
  intro j k
  apply (InfinitePlace.Completion.isometry_extensionEmbedding v).injective
  suffices h : raw (frameCurve ⟨p,some i⟩ (t+u)) v =
      raw (frameCurve ⟨p,some i⟩ t * frameCurve ⟨p,some i⟩ u) v from
    congrArg (fun a : Mat => a j k) h
  simp only [raw_mul,Pi.mul_apply,eval_frame]
  split
  · cases p <;> exact axis_add _ _ _
  exact (one_mul _).symm

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.step_zero
#print axioms JSP1038.Direct.Directions.step_special
#print axioms JSP1038.Direct.Directions.step_add
end
end UnitAdjointStep

-- AdjointNull
section UnitAdjointNull

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1220000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat
open JSP1038.Fiber
open Triangle (archComplex)
variable {n : ℕ} {U : Level K}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


variable (v : invariants M.bottomAction U)
variable (ι : Index K ≃ Fin (n+1)) (u : (archComplex w).Total U)
variable (s : Fin (n+1) → Frame K) (i : Fin (n+1))

variable (B : RamanujanBound.Cusp.Domain 2 K) (x : G K)

def regular : Prop :=
  controlled (D.productAt w v ι u s i) ∧
  controlled (fun y => Adjoint.D path (D.productAt w v ι u s i) y (s i))

theorem null_current (d : FromSeries M L) (h : D.regular w v ι u s i) :
    Null B x (fun y => Adjoint.D path (D.productAt w v ι u s i) y (s i)) := by
  refine ⟨Fiber.integrable B x h.2,?_⟩
  rcases e : s i with ⟨p,_ | j⟩
  · have z : D.productAt w v ι u s i = fun _ => 0 := funext (D.product_central w v ι u s i p e)
    simp [z,Adjoint.D,mean]
  · refine mean_flow B x (D.product_left w v ι u s i) h.1 (step p j)
      (step_zero p j) (step_special p j) (step_add p j) ?_ ?_
    · intro y
      have q : (fun t => y * step p j t) = path y ⟨p,some j⟩ := by
        funext t
        exact Prod.ext (mul_one _) rfl
      simp only [congrFun q]
      exact (D.product_diff w v ι u s i d y _).hasDerivAt
    · rw [← e]
      exact h.2

def regularIn : {m : ℕ} → (Index K ≃ Fin m) → (archComplex w).Total U → Prop
  | 0, _, _ => True
  | _+1, σ, a => ∀ t j, D.regular w v σ a t j

theorem null_pair {m : ℕ} (σ : Index K ≃ Fin m) (d : FromSeries M L)
    (h : D.regularIn w v σ u) (hm : 0 < m) :
    Null B x (D.pairAt w v σ ((archComplex w).diff U u)) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [D.pairAt_d w v d σ u]
    refine Null.sum fun j => Null.smul (Null.sum fun t => ?_) _
    exact D.null_current w v σ u t j B x d (h t j)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.null_current
#print axioms JSP1038.Direct.Directions.null_pair
end
end UnitAdjointNull

-- TangentInjection
section UnitTangentInjection

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Triangle (readAt archComplex)
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (d : FromSeries M L)

theorem translates_detect (v : W K ⊗[ℂ] (M.fin : Type))
    (h : ∀ y, (D.triangularOrigin w d).ev (M.bottomAction y v) = 0) : v = 0 := by
  apply D.separates_form
  intro y
  have z : D.realizedSample w d (M.bottomAction y v) = 0 := h y
  have e := D.read_realized w d (M.bottomAction y v)
  rw [z,Triangle.read_nil] at e
  apply AlternatingMap.ext
  intro s
  funext x
  exact D.sample_detects w _ x (congrFun e.symm x) s

theorem triangular_injective (U : Level K) :
    Function.Injective ((D.triangularOrigin w d).form U) :=
  Origin.faithful _ _ (D.translates_detect w d)

theorem density_detects (U : Level K) (v : invariants M.bottomAction U)
    (h : ∀ y x, density (D.field v.val y) x = 0) : v = 0 := by
  apply Subtype.ext
  apply D.injective
  funext y
  apply AlternatingMap.ext
  intro s
  funext x
  have e := (density_zero _ _).mp (h y x) s
  change D.field v.val y s x = D.field 0 y s x
  rw [map_zero]
  exact e

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.translates_detect
#print axioms JSP1038.Direct.Directions.triangular_injective
#print axioms JSP1038.Direct.Directions.density_detects
end
end UnitTangentInjection

-- AdjointLimit
section UnitAdjointLimit

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1700000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat
open JSP1038.Fiber Filter Topology
open Triangle (archComplex)
variable {n : ℕ} {U : Level K}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


variable (v : invariants M.bottomAction U)

variable (d : FromSeries M L)

def massAt (x : G K) : ℂ := D.mass d U v (point U x)

theorem massAt_left : Left (D.massAt v d) := by
  intro γ x
  have e : point U x = point U (diagonal γ * x) :=
    Quot.sound (r := ident U) ⟨γ,1,(rightGroup U).one_mem.1,(rightGroup U).one_mem.2,
      (mul_one _).symm⟩
  rw [massAt,massAt,e]

def approximated : Prop :=
  ∃ u : ℕ → (archComplex w).Total U, (∀ i, D.regularIn w v order (u i)) ∧
    (∀ x, Tendsto (fun i => D.pairAt w v order ((archComplex w).diff U (u i)) x)
      atTop (𝓝 (D.massAt v d x))) ∧
    ∃ C : ℝ, ∀ i x, ‖D.pairAt w v order ((archComplex w).diff U (u i)) x‖ ≤ C

theorem zero_of_approximated (h : D.approximated w v d) : v = 0 := by
  obtain ⟨u,k,t,C,b⟩ := h
  let B : RamanujanBound.Cusp.Domain 2 K := Classical.arbitrary _
  have c : controlled (D.massAt v d) := by
    refine ⟨Complex.continuous_ofReal.comp ((D.mass_continuous d U v).comp
      (show Continuous (point U) from continuous_quot_mk)),C,fun x => ?_⟩
    exact le_of_tendsto (t x).norm (Eventually.of_forall fun i => b i x)
  have z (x : G K) : D.massAt v d x = 0 := by
    apply mean_zero B x (D.massAt_left v d) c (fun y => D.mass_nonneg d U v (point U y))
      (fun _ => rfl)
    exact Null.limit (fun i => D.null_pair w v (u i) B x order d (k i)
      (Triangle.positive_dimension w)) t ⟨C,b⟩
  exact D.density_detects U v fun y x => Complex.ofReal_eq_zero.mp (z (y,x))

theorem no_exact (p : ∀ a : invariants M.bottomAction U, ∀ u,
    (archComplex w).diff U u = (D.triangularOrigin w d).form U a → D.approximated w a d) :
    Triangle.NoExact (D.triangularOrigin w d) U := by
  rintro a ⟨u,e⟩
  exact D.zero_of_approximated w a d (p a u e)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.massAt_left
#print axioms JSP1038.Direct.Directions.zero_of_approximated
#print axioms JSP1038.Direct.Directions.no_exact
end
end UnitAdjointLimit

-- TangentCohomology
section UnitTangentCohomology

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 5100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Triangle (ClosedAtOrigin NoExact small)
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (d : FromSeries M L)
local instance : AddCommGroup
    ((Tangent.arch K).W ⊗[ℂ] (Flath.restricted M.factors.twisted.ref : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem triangle_embeds (c : ClosedAtOrigin (D.triangularOrigin w d))
    (f : ∀ U : Level K, small U → FiniteDimensional ℚ (Period.H U (bottomDegree K)))
    (p : ∀ U, small U → NoExact (D.triangularOrigin w d) U) :
    Embeds (Copies M.factors.twisted.action) (targetAction K (bottomDegree K)) ∧
      Embeds M.factors.twisted.action (totalAction K) :=
  Triangle.bottom_classes M.factors.twisted.action (D.triangularOrigin w d) c f p
    M.factors.smooth_twist

end JSP1038.Direct.Directions

namespace JSP1038.Direct
open NumberField Flat.Triangle MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open LocalCorrespondence (IsLocalLanglandsData)
set_option maxHeartbeats 5200000
variable {K : Type} [Field K] [NumberField K]

local instance {V : Type} [AddCommGroup V] [Module ℂ V] :
    AddCommGroup (TensorProduct ℂ (Realization.Model.W K) V) :=
  Module.addCommMonoidToAddCommGroup ℂ

def GeometryAt (w : InfinitePlace K) (E : Curve K) : Prop :=
  ∀ a ε r, IsLocalLanglandsData a ε r →
    ∀ (ψ : AutomorphicRepresentation.Fam K 2)
      (D : MainClauses.ArithmeticGeometry.Field.Factors K)
      (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model r π ψ)
      (L : Probe.Local M.infinity),
    AbelGeometry.IsEtaleModular ε r (abelian E) 1 ψ D →
    π.Cuspidal → π.Rec r ψ → ArchType ψ → Models M.c →
    ∀ S : Directions M L, ∀ d : FromSeries M L,
      ClosedAtOrigin (S.triangularOrigin w d) ∧
      ∀ U, small U → NoExact (S.triangularOrigin w d) U

theorem via_triangles (w : InfinitePlace K) (E : Curve K) (b : Bottom E)
    (f : ∀ U : Level K, small U → FiniteDimensional ℚ (Period.H U (bottomDegree K)))
    (geo : GeometryAt w E) : Realized E := by
  obtain ⟨a,ε,r,l,ψ,D,π,M,L,m,c,h,ht,hm,d,inj,ran,injM,p,all⟩ := b
  obtain ⟨S⟩ := directions M L d
  obtain ⟨closed,detect⟩ := geo a ε r l ψ D π M L m c h ht hm S d
  obtain ⟨low,total⟩ := S.triangle_embeds w d closed f detect
  exact ⟨a,ε,r,l,ψ,D,π,M,L,m,c,h,ht,hm,d,inj,ran,low,total,injM,p,all⟩

theorem via_triangles_of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (w : InfinitePlace K) (E : Curve K) (he : integralEnd E)
    (f : ∀ U : Level K, small U → FiniteDimensional ℚ (Period.H U (bottomDegree K)))
    (geo : GeometryAt w E) : Realized E :=
  via_triangles w E (bottom_of_two modular compat E he) f geo

end JSP1038.Direct
#print axioms JSP1038.Direct.Directions.triangle_embeds
#print axioms JSP1038.Direct.via_triangles_of_two
end
end UnitTangentCohomology

-- ClosedCohomology
section UnitClosedCohomology

noncomputable section
namespace JSP1038.Direct
open NumberField Flat.Triangle MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open LocalCorrespondence (IsLocalLanglandsData)
set_option maxHeartbeats 5200000
variable {K : Type} [Field K] [NumberField K]

local instance {V : Type} [AddCommGroup V] [Module ℂ V] :
    AddCommGroup (TensorProduct ℂ (Realization.Model.W K) V) :=
  Module.addCommMonoidToAddCommGroup ℂ

def NonExactAt (w : InfinitePlace K) (E : Curve K) : Prop :=
  ∀ a ε r, IsLocalLanglandsData a ε r →
    ∀ (ψ : AutomorphicRepresentation.Fam K 2)
      (D : MainClauses.ArithmeticGeometry.Field.Factors K)
      (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model r π ψ)
      (L : Probe.Local M.infinity),
    AbelGeometry.IsEtaleModular ε r (abelian E) 1 ψ D →
    π.Cuspidal → π.Rec r ψ → ArchType ψ → Models M.c →
    ∀ S : Directions M L, ∀ d : FromSeries M L,
      ∀ U, small U → NoExact (S.triangularOrigin w d) U

theorem via_closed_forms (w : InfinitePlace K) (E : Curve K) (b : Bottom E)
    (f : ∀ U : Level K, small U → FiniteDimensional ℚ (Period.H U (bottomDegree K)))
    (geo : NonExactAt w E) : Realized E := by
  obtain ⟨a,ε,r,l,ψ,D,π,M,L,m,c,h,ht,hm,d,inj,ran,injM,p,all⟩ := b
  obtain ⟨S⟩ := directions M L d
  have detect := geo a ε r l ψ D π M L m c h ht hm S d
  obtain ⟨low,total⟩ := S.triangle_embeds w d (S.origin_closed w d) f detect
  exact ⟨a,ε,r,l,ψ,D,π,M,L,m,c,h,ht,hm,d,inj,ran,low,total,injM,p,all⟩

theorem via_closed_forms_of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (w : InfinitePlace K) (E : Curve K) (he : integralEnd E)
    (f : ∀ U : Level K, small U → FiniteDimensional ℚ (Period.H U (bottomDegree K)))
    (geo : NonExactAt w E) : Realized E :=
  via_closed_forms w E (bottom_of_two modular compat E he) f geo

end JSP1038.Direct
#print axioms JSP1038.Direct.via_closed_forms_of_two
end
end UnitClosedCohomology

-- BettiCohomology
section UnitBettiCohomology

noncomputable section
namespace JSP1038.Direct
open NumberField Flat.Triangle MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open LocalCorrespondence (IsLocalLanglandsData)
set_option maxHeartbeats 5200000
variable {K : Type} [Field K] [NumberField K]

theorem via_betti_of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (w : InfinitePlace K) (E : Curve K) (he : integralEnd E)
    (geo : NonExactAt w E) : Realized E :=
  via_closed_forms_of_two modular compat w E he (fun _ h => Siegel.betti _ h _) geo

end JSP1038.Direct
#print axioms JSP1038.Direct.via_betti_of_two
end
end UnitBettiCohomology

-- AdjointCohomology
section UnitAdjointCohomology

noncomputable section
namespace JSP1038.Direct
open NumberField Flat.Triangle MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open LocalCorrespondence (IsLocalLanglandsData)
set_option maxHeartbeats 750000
variable {K : Type} [Field K] [NumberField K]

local instance {V : Type} [AddCommGroup V] [Module ℂ V] :
    AddCommGroup (TensorProduct ℂ (Realization.Model.W K) V) :=
  Module.addCommMonoidToAddCommGroup ℂ

namespace Directions
open Realization.Model
open scoped TensorProduct
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def canApproximate (w : InfinitePlace K) (d : FromSeries M L) (U : Level K) : Prop :=
  ∀ v : invariants M.bottomAction U, ∀ u, (archComplex w).diff U u =
    (D.triangularOrigin w d).form U v → D.approximated w v d

theorem detection (w : InfinitePlace K) (d : FromSeries M L) (U : Level K)
    (h : D.canApproximate w d U) : NoExact (D.triangularOrigin w d) U :=
  D.no_exact w d h
end Directions

def ApproximationAt (w : InfinitePlace K) (E : Curve K) : Prop :=
  ∀ a ε r, IsLocalLanglandsData a ε r →
    ∀ (ψ : AutomorphicRepresentation.Fam K 2)
      (D : MainClauses.ArithmeticGeometry.Field.Factors K)
      (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model r π ψ)
      (L : Probe.Local M.infinity),
    AbelGeometry.IsEtaleModular ε r (abelian E) 1 ψ D →
    π.Cuspidal → π.Rec r ψ → ArchType ψ → Models M.c →
    ∀ S : Directions M L, ∀ d : FromSeries M L,
      ∀ U, small U → S.canApproximate w d U

theorem via_approximation_of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (w : InfinitePlace K) (E : Curve K) (he : integralEnd E)
    (geo : ApproximationAt w E) : Realized E := by
  apply via_betti_of_two modular compat w E he
  intro a ε r l ψ D π M L m c h ht hm S d U hu
  exact S.detection w d U (geo a ε r l ψ D π M L m c h ht hm S d U hu)

end JSP1038.Direct
#print axioms JSP1038.Direct.via_approximation_of_two
end
end UnitAdjointCohomology

-- CuspApproximation
section UnitCuspApproximation

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat
open Triangle (archComplex)
open Filter Topology Siegel
variable {U : Level K}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


variable (v : invariants M.bottomAction U) (d : FromSeries M L) (S : EndData U)


local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)

theorem shrink_pair {j : ℕ} (σ : Index K ≃ Fin j) (u : (archComplex w).Total U)
    (x : G K) : ∀ᶠ n in atTop,
    D.pairAt w v σ (shrink w S n u) x = D.pairAt w v σ u x := by
  filter_upwards [shrink_eq w S u j x.1 (Triangle.tag x.2) (Triangle.position w x.2)] with n hn
  unfold pairAt pair
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  exact congrArg (fun F : Coeff (Triangle.Space w) j => F
    (fun i => Triangle.forward w x.2 (Triangle.projectTangent w (frameAxis (t i))))) hn

theorem shrink_mass (u : (archComplex w).Total U)
    (e : (archComplex w).diff U u = (D.triangularOrigin w d).form U v) (x : G K) :
    Tendsto (fun n => D.pairAt w v order ((archComplex w).diff U (shrink w S n u)) x)
      atTop (𝓝 (D.massAt v d x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [D.shrink_pair w v S order ((D.triangularOrigin w d).form U v) x] with n hn
  rw [shrink_diff,e,hn,D.pairAt_origin]; rfl

def stripEstimates : Prop :=
  ∀ a : invariants M.bottomAction U,
    (∀ (u : (archComplex w).Total U) (n : ℕ), D.regularIn w a order (shrink w S n u)) ∧
    ∃ C : ℝ, ∀ n x,
      ‖D.pairAt w a order (shrink w S n ((D.triangularOrigin w d).form U a)) x‖ ≤ C

theorem approx_of_estimates (h : D.stripEstimates w d S) : D.canApproximate w d U := by
  intro a u e
  obtain ⟨k,C,b⟩ := h a
  refine ⟨fun n => shrink w S n u,k u,D.shrink_mass w a d S u e,C,fun n x => ?_⟩
  rw [shrink_diff,e]
  exact b n x

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.shrink_pair
#print axioms JSP1038.Direct.Directions.shrink_mass
#print axioms JSP1038.Direct.Directions.approx_of_estimates
end
end UnitCuspApproximation

-- DecayEstimates
section UnitDecayEstimates

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1650000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Siegel JSP1038.Fiber
open Triangle (archComplex)
variable {n : ℕ} {U : Level K}
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (v : invariants M.bottomAction U) (d : FromSeries M L) (S : EndData U)

def regularForms (S : EndData U) :=
  ∀ (u : (archComplex w).Total U) (k m : ℕ) (s : Fin m → Frame K) (b : Frame K),
    regularRead w S (shrink w S k u) s b

include d in
theorem regular_shrink (h : regularForms w S) (u : (archComplex w).Total U)
    (k : ℕ) (ι : Index K ≃ Fin n) : D.regularIn w v ι (shrink w S k u) := by
  cases n with
  | zero => trivial
  | succ m =>
    intro s i
    unfold regular
    rcases e : s i with ⟨p,_ | j⟩
    · have z : D.productAt w v ι (shrink w S k u) s i = fun _ => 0 :=
        funext (D.product_central w v ι (shrink w S k u) s i p e)
      rw [z]
      have q : controlled (K := K) (fun _ => 0) := ⟨continuous_const,0,fun _ => (norm_zero).le⟩
      exact ⟨q,by simpa only [Adjoint.D,deriv_const] using q⟩
    · exact D.term_control w v d (frameVector ∘ (s ∘ ι)) (i.removeNth s)
        S (shrink w S k u) p j (h u k m _ _)

theorem estimates (h : regularForms w S)
    (k : ∀ (a : invariants M.bottomAction U) (s : Fin (bottomDegree K) → Frame K) y,
      moderate S y (fun j => read w s
        (shrink w S j ((D.triangularOrigin w d).form U a)) y)) :
    D.stripEstimates w d S := by
  intro a
  refine ⟨fun u i => D.regular_shrink w a d S h u i order,?_⟩
  let f := fun j => shrink w S j ((D.triangularOrigin w d).form U a)
  choose B b using (fun s => D.term_bound w a d (frameVector ∘ (s ∘ order)) s S f (k a s))
  refine ⟨∑ s, B s,fun i x => ?_⟩
  unfold pairAt pair
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => b s i x)

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.regular_shrink
#print axioms JSP1038.Direct.Directions.estimates
end
end UnitDecayEstimates

-- HeightEstimates
section UnitHeightEstimates

noncomputable section
namespace JSP1038.Direct.Directions
open Tangent Adelic Realization.Model NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
open Flat

open Siegel
open Triangle (archComplex)
open scoped Matrix.Norms.Elementwise
variable {U : Level K} (S : EndData U)
variable {r : LocalCorrespondence.Rec} {π : AutomorphicRepresentation.Rep K 2}
variable {ψ : AutomorphicRepresentation.Fam K 2}
variable {M : Realization.Model r π ψ} {L : Probe.Local M.infinity} (D : Directions M L)
local instance : AddCommGroup (W K ⊗[ℂ] (M.fin : Type)) :=
  Module.addCommMonoidToAddCommGroup ℂ


local instance : Fintype {v : InfinitePlace K // v.IsComplex} :=
  @Subtype.fintype (InfinitePlace K) InfinitePlace.IsComplex (fun _ => Classical.propDecidable _)
    (@InfinitePlace.fintype K _ _)


theorem reads_regular : regularForms w S := by
  intro u k m s b y
  let a := (archComplex w).evaluate m (shrink w S k u) y
  have e : (fun x => Adjoint.D moveAt (read w s (shrink w S k u) y) x b) =
      (fun x => fderiv ℝ (Triangle.observe w a frameAxis x s) 1
        (Triangle.rightField (frameAxis b) 1)) :=
    funext fun x => (Triangle.values_jet w a frameAxis frameCurve frame_zero frame_tag frame_jet
      x s b).deriv
  refine ⟨read_cont w a frameAxis s,?_,moderate_fixed w u frameAxis s S k y,?_⟩
  · rw [e]
    exact jet_cont w a frameAxis s _
  · rw [e]
    exact moderate_jet w u frameAxis s S k y _

theorem strip_proved (d : FromSeries M L) : D.stripEstimates w d S := by
  apply D.estimates w d S (reads_regular w S)
  intro v s y
  apply moderate_all w ((D.triangularOrigin w d).form U v) frameAxis s S y _ (frame_span w)
  intro t
  obtain ⟨C,p,k⟩ := clip_shape w S y
  obtain ⟨B,_,q⟩ := D.field_decay v.val y (frameVector ∘ (t ∘ order)) p 0
  refine ⟨B,fun n x z h => ?_⟩
  rw [(D.triangularOrigin w d).eval]
  have a := D.read_axis w d (M.bottomAction y v.val) (clippedPoint w S y n x) t
  refine (congrArg norm a).le.trans ?_
  have g := k n x z h
  have l := q (clippedPoint w S y n x) (Real.exp (depth S y n x z))
    (Real.one_le_exp_iff.mpr (le_max_left _ _)) g.1 g.2
  rw [pow_zero,mul_one] at l
  exact l

end JSP1038.Direct.Directions
#print axioms JSP1038.Direct.Directions.reads_regular
#print axioms JSP1038.Direct.Directions.strip_proved
end
end UnitHeightEstimates

-- CuspCohomology
section UnitCuspCohomology
noncomputable section
namespace JSP1038.Direct
open NumberField Flat.Triangle MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open LocalCorrespondence (IsLocalLanglandsData)
set_option maxHeartbeats 750000
variable {K : Type} [Field K] [NumberField K]

local instance {V : Type} [AddCommGroup V] [Module ℂ V] :
    AddCommGroup (TensorProduct ℂ (Realization.Model.W K) V) :=
  Module.addCommMonoidToAddCommGroup ℂ

def CuspBoundsAt (w : InfinitePlace K) (E : Curve K) : Prop :=
  ∀ a ε r, IsLocalLanglandsData a ε r →
    ∀ (ψ : AutomorphicRepresentation.Fam K 2)
      (D : MainClauses.ArithmeticGeometry.Field.Factors K)
      (π : AutomorphicRepresentation.Rep K 2) (M : Realization.Model r π ψ)
      (L : Probe.Local M.infinity),
    AbelGeometry.IsEtaleModular ε r (abelian E) 1 ψ D →
    π.Cuspidal → π.Rec r ψ → ArchType ψ → Models M.c →
    ∀ S : Directions M L, ∀ d : FromSeries M L,
      ∀ U, small U → ∃ R : Siegel.EndData U, S.stripEstimates w d R

theorem via_cusp_bounds_of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (w : InfinitePlace K) (E : Curve K) (he : integralEnd E)
    (geo : CuspBoundsAt w E) : Realized E := by
  apply via_approximation_of_two modular compat w E he
  intro a ε r l ψ D π M L m c h ht hm S d U hu
  obtain ⟨R,hR⟩ := geo a ε r l ψ D π M L m c h ht hm S d U hu
  exact S.approx_of_estimates w d R hR

end JSP1038.Direct
#print axioms JSP1038.Direct.via_cusp_bounds_of_two
end
end UnitCuspCohomology

-- ArithmeticReduction
section UnitArithmeticReduction

noncomputable section
namespace JSP1038.Direct
open NumberField Flat.Triangle MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry
open LocalCorrespondence (IsLocalLanglandsData)
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] [NumberField K]

theorem cusp_bounds (w : InfinitePlace K) (E : Curve K) : CuspBoundsAt w E := by
  intro a ε r l ψ D π M L m c h ht hm A d U hu
  obtain ⟨S⟩ := Siegel.endData U
  exact ⟨S,A.strip_proved w S d⟩

theorem realized_of_two
    (modular : ∀ a ε rec, IsLocalLanglandsData a ε rec → AbelGeometry.Modularity ε rec K)
    (compat : ∀ a ε rec, IsLocalLanglandsData a ε rec → Place.Compatibility rec K)
    (E : Curve K) (he : integralEnd E) : Realized E := by
  let w : InfinitePlace K := Classical.arbitrary _
  exact via_cusp_bounds_of_two modular compat w E he (cusp_bounds w E)

end JSP1038.Direct
#print axioms JSP1038.Direct.cusp_bounds
#print axioms JSP1038.Direct.realized_of_two
end
end UnitArithmeticReduction
