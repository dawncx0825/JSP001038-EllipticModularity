import Geometry
import GlobalIrreducible
import Results.AllFields.AbelianVarieties.Assembly
import Results.AllFields.AbelianVarieties.CechClass
import Results.AllFields.AbelianVarieties.CechKernel
import Results.AllFields.AbelianVarieties.InertiaAndWeights
import Results.AllFields.AbelianVarieties.MultiplicationOnCohomology
import Results.AllFields.AbelianVarieties.NeronOggShafarevich
import Results.AllFields.AbelianVarieties.Projectivity
import Results.AllFields.AbelianVarieties.TateModuleDuality
import Results.AllFields.AbelianVarieties.TorsionCharacterClasses
import Results.AllFields.WeilDeligne.Main

-- Thorne
section UnitThorne

/-! A formulation with the restricted tensor action and the two embeddings
visible, and with no auxiliary automorphic or analytic model in the conclusion.
The prime used at v can be chosen independently of all the other places. -/
noncomputable section
namespace JSP1038
open Matrix NumberField Filter Topology
open LocalCorrespondence (IsLocalLanglandsData lf Irr LF)
open MainClauses.AbelianCuspForms (GaloisGroup)
open MainClauses.ArithmeticGeometry
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsCohomology)
open Direct
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K]

theorem away_prime (v : FiniteTensor.Place K) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∉ v.asIdeal := by
  by_cases h : ((2 : ℕ) : 𝓞 K) ∈ v.asIdeal
  · refine ⟨3,Nat.prime_three,fun p => ?_⟩
    have k := v.asIdeal.sub_mem p h
    have q : (1 : 𝓞 K) ∈ v.asIdeal := by convert k using 1; norm_num
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr q)
  · exact ⟨2,Nat.prime_two,h⟩

def Thorne26 (E : Curve K) : Prop :=
  LocalCorrespondence.LLC ∧
  ∃ (σ : ∀ v : FiniteTensor.Place K, Irr (lf v) 2)
    (F : FiniteTensor.Factors (fun v => (σ v).V)),
    (∀ v, F.localRep v = (σ v).π) ∧
    F.action.IsIrreducible ∧ (∀ x, ∀ᶠ g in 𝓝 (1 : Gf K), F.action g x = x) ∧
    Embeds (Copies F.action) (targetAction K (bottomDegree K)) ∧
    Embeds F.action (totalAction K) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ),
      IsCohomology E.X.hom 1 ρ ∧ IsIrreducible ρ ∧
      ∀ v : FiniteTensor.Place K, (ℓ : 𝓞 K) ∉ v.asIdeal →
        (∃ R, Place.IsRestriction ρ v R ∧ ∃ V, Place.IsGrothendieck R V) ∧
        ∀ R, Place.IsRestriction ρ v R → ∀ V, Place.IsGrothendieck R V →
          ∀ a ε rec, IsLocalLanglandsData a ε rec →
          ∀ ι : PadicAlgCl ℓ ≃+* ℂ, ∃ B : GL (Fin 2) ℂ,
            (rec _ 2 (σ v)).N * B.val = B.val * V.N.map ι.toRingHom ∧
            ∀ w, (rec _ 2 (σ v)).ρ w * B.val =
              B.val * (LF.nrm (1/2) w • (V.ρ w).map ι.toRingHom)

theorem thorne_of_realized (E : Curve K) (h : Realized E) : Thorne26 E := by
  obtain ⟨a,ε,r,l,ψ,D,π,M,L,m,_,_,_,_,_,_,_,b,t,_,_,q⟩ := h
  have llc : LocalCorrespondence.LLC :=
    LocalCorrespondence.local_langlands_of_supercuspidal_correspondence
      LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  refine ⟨llc,fun v => LocalParameter.halfTwist (M.c.fin v),M.factors.twisted,
    fun _ => rfl,M.global_irred,M.factors.twisted.smooth_action,b,t,?_⟩
  intro ℓ hl
  obtain ⟨ρ,p,i,k⟩ := q ℓ
  refine ⟨dual ρ,(m.cohomology ℓ ρ p).1,i,fun v hv => ⟨?_,?_⟩⟩
  · obtain ⟨ι⟩ := coefficient_iso ℓ
    obtain ⟨V,R,u,z⟩ := ((k ι).2.2 v).1
    rcases z with e|e
    · exact ⟨R,u,V,e.2⟩
    · exact (hv e.1).elim
  · intro R u V z a' ε' r' l' ι
    obtain ⟨B,bN,bW⟩ := ((k ι).2.2 v).2 V ⟨R,u,Or.inl ⟨hv,z⟩⟩
    obtain ⟨C,cN,cW⟩ := llc.2.2.2.2.2.1 a ε r a' ε' r' l l' _ 2
      (LocalParameter.halfTwist (M.c.fin v))
    refine ⟨C * B,?_,fun w => ?_⟩
    · rw [Units.val_mul,← Matrix.mul_assoc,cN,Matrix.mul_assoc,bN,Matrix.mul_assoc]
    · rw [Units.val_mul,← Matrix.mul_assoc,cW,Matrix.mul_assoc,bW,Matrix.mul_assoc]

end JSP1038
#print axioms JSP1038.away_prime
#print axioms JSP1038.thorne_of_realized
end
end UnitThorne

-- ModularityOnly
section UnitModularityOnly

/-! Use only the modularity branch of gln's AbelGeometry assembly. The
converse Fontaine–Mazur branch is not needed for this direction. -/
namespace JSP1038.Direct
open MainClauses.ArithmeticGeometry LocalCorrespondence
variable {K : Type} [Field K] [NumberField K]

open MainClauses.ArithmeticGeometry.AbelGeometry in
theorem forward_modularity (a ε rec) (h : IsLocalLanglandsData a ε rec) :
    AbelGeometry.Modularity ε rec K :=
  RepresentationIsomorphism.modularity h K
    (MainClauses.ArithmeticGeometry.Field.abelianVarieties.2
      AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings).1
    (st_comparison (st_level cechCohomologyIsKernel_holds cechClassAdditiveNatural_holds) st_kill)
    st_projective st_local st_reduction

theorem forward_product (E : Curve K) (he : integralEnd E) : Corresponds E :=
  of_two forward_modularity (fun a ε r h => (Place.result.2 a ε r h K).1) E he

end JSP1038.Direct
#print axioms JSP1038.Direct.forward_modularity
#print axioms JSP1038.Direct.forward_product
end UnitModularityOnly

-- JSP001038
section UnitJSP001038

/-! JSP-001038. The curve hypothesis is over K, including when geometric
endomorphisms appear over an extension. All local data are constructed. -/
namespace JSP1038
open Direct MainClauses.ArithmeticGeometry
variable {K : Type} [Field K] [NumberField K]

theorem cohomological_realization (E : Curve K) (he : integralEnd E) : Realized E :=
  realized_of_two forward_modularity (fun a ε r h => (Place.result.2 a ε r h K).1) E he

theorem jsp_001038 (E : Curve K) (he : integralEnd E) : Thorne26 E :=
  thorne_of_realized E (cohomological_realization E he)

end JSP1038
#print axioms JSP1038.cohomological_realization
#print axioms JSP1038.jsp_001038
end UnitJSP001038
