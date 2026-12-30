import SeriesGeneration

noncomputable section
namespace JSP1038.Direct.RealVector
open Matrix Tangent JSP1038.Compact Series
set_option maxHeartbeats 4800000

def asGL (g : SO) : GL (Fin 2) ℝ :=
  let h := (mem_specialUnitaryGroup_iff.mp g.property).1
  ⟨g.val, star g.val, mem_unitaryGroup_iff.mp h, mem_unitaryGroup_iff'.mp h⟩

theorem at_rotation (e : ℕ) (i : Bool) (g : SO) :
    wave e i 0 (asGL g) = (rotation g 0 0 - signI i * rotation g 0 1)^2 := by
  obtain ⟨u,h⟩ := mem_specialUnitaryGroup_iff.mp g.property
  have r : radius g.val = 1 := by rw [radius,(orthogonal _ u).1]; simp
  change term e i 0 g.val = _
  rw [term,r,h]
  have dz : z i g.val = rotation g 0 0 - signI i * rotation g 0 1 := by
    change rotation g 1 1 + signI i * rotation g 1 0 = _
    rw [(rotation_rows g).1,(rotation_rows g).2,mul_neg,sub_eq_add_neg]
  simp [delta,dz]

def lift (e : ℕ) : maps symmetric →ₗ[ℂ] Functions ℝ :=
  (Ladder.mode Complex.I).smulRight (wave e false 0) +
    (Ladder.mode (-Complex.I)).smulRight (wave e true 0)

theorem lift_apply (e : ℕ) (x : maps symmetric) (g : SO) :
    lift e x (asGL g) = Probe.realEval x g := by
  change Ladder.mode Complex.I x * wave e false 0 (asGL g) +
    Ladder.mode (-Complex.I) x * wave e true 0 (asGL g) = _
  rw [at_rotation,at_rotation,real_read]
  simp [signI]

theorem lift_inj (e : ℕ) : Function.Injective (lift e) := by
  intro x y h
  apply Probe.real_inj
  funext g
  rw [← lift_apply e,← lift_apply e,h]

theorem in_block {e : Fin 2 → ℕ} (h : e 0 % 2 = e 1 % 2) (i : Bool) (n : ℕ) :
    wave (e 0) i n ∈ moduleR e :=
  (real_mem h _).mpr ⟨principal e h i n, discrete _ _ _⟩

def tests {e : Fin 2 → ℕ} (h : e 0 % 2 = e 1 % 2) :
    Tests (𝕜 := ℝ) (maps symmetric) (moduleR e : Set (Functions ℝ)) :=
  have mem (x : maps symmetric) : lift (e 0) x ∈ moduleR e :=
    (moduleR e).add_mem ((moduleR e).smul_mem (Ladder.mode Complex.I x) (in_block h false 0))
      ((moduleR e).smul_mem (Ladder.mode (-Complex.I) x) (in_block h true 0))
  ⟨lift (e 0),mem,fun x hx => real_gen h (mem x)
    (fun eq => hx (lift_inj (e 0) (eq.trans (map_zero _).symm)))⟩

end JSP1038.Direct.RealVector
#print axioms JSP1038.Direct.RealVector.tests
#print axioms JSP1038.Direct.RealVector.lift_apply
