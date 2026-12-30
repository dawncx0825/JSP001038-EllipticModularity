import OrbitChoice

noncomputable section
namespace JSP1038.Window
open Filter Topology
open scoped Classical
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

variable {B : Type} (π : X → B)
variable (stable : ∀ x, ∀ᶠ y in 𝓝 x, π y = π x)
  (compat : ∀ (g : Γ) {x y}, π x = π y → π (g • x) = π (g • y))

omit [TopologicalSpace X] in
include compat in
theorem choose_fiber {x y : X} (e : π x = π y) : choosePart π Γ x = choosePart π Γ y := by
  apply choose_eq
  exact congrArg Set.range (funext fun g => compat g e)

include stable compat in
theorem locally_selected (x : X) (g : Γ) :
    ∀ᶠ y in 𝓝 x, selected π Γ (g • y) ↔ selected π Γ (g • x) := by
  filter_upwards [stable x] with y h
  rw [selected,selected,compat g h,choose_smul,choose_smul,choose_fiber π compat h]

variable [LocallyCompactSpace X] [ProperlyDiscontinuousSMul Γ X] [ContinuousConstSMul Γ X]

def ofHeight (H : X → ℝ) (hc : Continuous H)
    (cpt : ∀ b c, ∃ S : Set X, IsCompact S ∧ ∀ x, π x = b → H x ≤ c → x ∈ S)
    (stable : ∀ x, ∀ᶠ y in 𝓝 x, π y = π x)
    (compat : ∀ (g : Γ) {x y}, π x = π y → π (g • x) = π (g • y)) :
    Data Γ X where
  selected := selected π Γ
  height := H
  reaches := reaches π Γ
  bounded x g := ⟨H (g • x) + 1,(hc.comp (continuous_const_smul g)).continuousAt.eventually
    (gt_mem_nhds (lt_add_one _))⟩
  stable := locally_selected π stable compat
  finite x c := by
    obtain ⟨L,hl,b⟩ := cpt (choosePart π Γ x) c
    obtain ⟨K,k,n⟩ := exists_compact_mem_nhds x
    have f : Set.Finite {g : Γ | ((g • ·) '' K ∩ L).Nonempty} := finite_disjoint_inter_image k hl
    refine ⟨f.toFinset,?_⟩
    filter_upwards [n,stable x] with y hy e
    intro g hg h
    apply f.mem_toFinset.mpr
    refine ⟨g • y,⟨y,hy,rfl⟩,b _ ?_ h⟩
    exact hg.trans ((choose_smul π g y).trans (choose_fiber π compat e))

end JSP1038.Window
#print axioms JSP1038.Window.ofHeight
