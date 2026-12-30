import ComplexPrincipal

noncomputable section
namespace JSP1038.Direct.ComplexVector
open Matrix Tangent JSP1038.Compact
set_option maxHeartbeats 4500000

def asGL (g : SU) : GL (Fin 2) ℂ :=
  let h := (mem_specialUnitaryGroup_iff.mp g.property).1
  ⟨g.val, star g.val, mem_unitaryGroup_iff.mp h, mem_unitaryGroup_iff'.mp h⟩

theorem diagonal (g : SU) : star (g.val 1 1) = g.val 0 0 := by
  have e : star g.val = adjugate g.val := by
    have h := (mem_specialUnitaryGroup_iff.mp g.property)
    calc
      star g.val = star g.val * (g.val * adjugate g.val) := by
        rw [mul_adjugate,h.2,one_smul,mul_one]
      _ = _ := by rw [← mul_assoc,mem_unitaryGroup_iff'.mp h.1,one_mul]
  have q := congrArg (fun m : Mat => m 1 1) e
  simpa [star_eq_conjTranspose,adjugate_fin_two] using q

theorem projection (v : Option Bool → ℂ) :
    unitVector.val.val 1 v = v (some false) := by
  let f := (evaluation adjoint).symm (LinearMap.proj (some false))
  have e : f.val 1 = (LinearMap.proj (some false) : (Option Bool → ℂ) →ₗ[ℂ] ℂ) :=
    (evaluation adjoint).apply_symm_apply _
  have m : f ∈ induced torus weight adjoint := by
    apply (reciprocity torus weight f).mpr
    intro t x
    simp [e,weights,adjointWeight]
  have he : unitVector = (⟨f,m⟩ : CW) := by
    apply line.injective
    rw [unitVector,LinearEquiv.apply_symm_apply]
    change 1 = f.val 1 (Pi.single (some false) 1)
    simp [e]
  rw [he]
  change f.val 1 v = _
  rw [e]
  rfl

theorem coeff (g : SU) :
    Probe.complexEval unitVector g = (g.val 0 0)^2 := by
  change unitVector.val.val g (Pi.single (some false) 1) = _
  rw [at_one,projection]
  change (g.val * traceless (Pi.single (some false) 1) * star g.val) 0 1 = _
  simp [traceless,Matrix.mul_apply,Fin.sum_univ_two,star_eq_conjTranspose]
  rw [← Complex.star_def,diagonal,pow_two]

theorem compact (g : SU) :
    vector (RingHom.id ℂ) 1 (asGL g) = view 1 unitVector g ∧
    vector (starRingEnd ℂ) 0 (asGL g) = view weyl unitVector g := by
  obtain ⟨u,h⟩ := mem_specialUnitaryGroup_iff.mp g.property
  have r : radius g.val = 1 := by rw [radius,mem_unitaryGroup_iff.mp u]; simp
  have p : phase g.val = 1 := by simp [phase,h]
  have w : (weyl * g).val 0 0 = -g.val 1 0 := by
    change ((!![0,-1;1,0] : Mat) * g.val) 0 0 = _
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  change poly 1 1 g.val = Probe.complexEval unitVector (1 * g) ∧
    star (poly 0 0 g.val) = Probe.complexEval unitVector (weyl * g)
  rw [one_mul,coeff,coeff,w,poly,poly,p,r,diagonal]
  simp [pow_two]

end JSP1038.Direct.ComplexVector
#print axioms JSP1038.Direct.ComplexVector.compact
