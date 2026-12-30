import Solution

/-! Independent statement test. No abbreviation for the curve, the
endomorphism condition, or the existence of the equivariant injections. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj
open Matrix NumberField NumberField.InfinitePlace JSP1038 Filter Topology
open LocalCorrespondence (IsLocalLanglandsData lf Irr LF)
open MainClauses.AbelianCuspForms (GaloisGroup)
open MainClauses.ArithmeticGeometry
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsCohomology)
open scoped DirectSum TensorProduct
set_option maxHeartbeats 5000000

theorem check_JSP001038 {K : Type} [Field K] [NumberField K]
    (X : Over (Spec (.of K))) [GrpObj X] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (dim : topologicalKrullDim X.left = 1)
    (endK : ∀ φ : X ⟶ X, IsMonHom φ → ∃ m : ℤ, φ = (𝟙 X)^m) :
    LocalCorrespondence.LLC ∧
    ∃ (σ : ∀ v : FiniteTensor.Place K, Irr (lf v) 2)
      (F : FiniteTensor.Factors (fun v => (σ v).V)),
      (∀ v, F.localRep v = (σ v).π) ∧
      F.action.IsIrreducible ∧ (∀ x, ∀ᶠ g in 𝓝 (1 : Gf K), F.action g x = x) ∧
      (∃ i : (⨁ _ : Fin (2 ^ nrRealPlaces K), (Flath.restricted F.ref : Type)) →ₗ[ℂ]
          (ℂ ⊗[ℚ] rationalDegree K (nrRealPlaces K + nrComplexPlaces K)),
        Function.Injective i ∧ ∀ g x, i (Copies F.action g x) =
          targetAction K (nrRealPlaces K + nrComplexPlaces K) g (i x)) ∧
      (∃ i : (Flath.restricted F.ref : Type) →ₗ[ℂ] (⨁ n : ℕ, (ℂ ⊗[ℚ] rationalDegree K n)),
        Function.Injective i ∧ ∀ g x, i (F.action g x) = totalAction K g (i x)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ρ : GaloisGroup K →* GL (Fin 2) (PadicAlgCl ℓ),
        IsCohomology X.hom 1 ρ ∧ IsIrreducible ρ ∧
        ∀ v : FiniteTensor.Place K, (ℓ : 𝓞 K) ∉ v.asIdeal →
          (∃ R, Place.IsRestriction ρ v R ∧ ∃ V, Place.IsGrothendieck R V) ∧
          ∀ R, Place.IsRestriction ρ v R → ∀ V, Place.IsGrothendieck R V →
          ∀ a ε rec, IsLocalLanglandsData a ε rec →
          ∀ j : PadicAlgCl ℓ ≃+* ℂ, ∃ B : GL (Fin 2) ℂ,
            (rec _ 2 (σ v)).N * B.val = B.val * V.N.map j.toRingHom ∧
            ∀ w, (rec _ 2 (σ v)).ρ w * B.val =
              B.val * (LF.nrm (1/2) w • (V.ρ w).map j.toRingHom) :=
  jsp_001038 { X := X, dimension := dim } endK

#check @JSP1038.jsp_001038
#check @check_JSP001038
#print axioms JSP1038.jsp_001038
#print axioms check_JSP001038
