import AmbientGram

noncomputable section
namespace JSP1038.Flat.Triangle
open Adelic Adelic.Gram Matrix NumberField Tangent VectorField
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K]

def adj (a : Ambient K) : Ambient K := fun v => (a v)ᴴ

omit [NumberField K] in
theorem gram_line (a : Ambient K) (t : ℝ) :
    gramMap (1 + t • a) = 1 + t • (a + adj a) + t^2 • gramMap a := by
  funext v
  simp only [gramMap,form,adj,Pi.add_apply,Pi.one_apply,Pi.smul_apply,
    conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,
    add_mul,mul_add,one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,sq]
  abel

theorem gram_deriv (a : Ambient K) :
    fderiv ℝ gramMap 1 a = a + adj a := by
  have j : HasDerivAt (fun t : ℝ => (1 : Ambient K) + t • a) a 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add (1 : Ambient K)
  have h := (gramMap_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ j
  have z : HasDerivAt (fun t : ℝ => gramMap (1 + t • a)) (a + adj a) 0 := by
    simp only [gram_line]
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).smul_const (a + adj a)).const_add
      (1 : Ambient K)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).smul_const (gramMap a)))
  simpa using! h.unique z

theorem bracket_kernel {a b : Ambient K} (ha : adj a = a) (hb : adj b = b) :
    fderiv ℝ gramMap 1 (lieBracket ℝ (rightField a) (rightField b) 1) = 0 := by
  rw [field_bracket,gram_deriv]
  have e : adj (a*b-b*a) = adj b * adj a - adj a * adj b := by
    funext v
    simp [adj,conjTranspose_mul]
  rw [e,ha,hb]
  abel

end JSP1038.Flat.Triangle
#print axioms JSP1038.Flat.Triangle.gram_deriv
#print axioms JSP1038.Flat.Triangle.bracket_kernel
