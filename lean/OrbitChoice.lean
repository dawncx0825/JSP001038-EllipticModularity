import OrbitWindow

noncomputable section
namespace JSP1038.Window
open Filter Topology
open scoped Classical
variable {Γ X : Type} [Group Γ] [MulAction Γ X]

variable {B : Type} (π : X → B)

def orbit (Γ : Type) [Group Γ] [MulAction Γ X] (x : X) := Set.range (fun g : Γ => π (g • x))
def choosePart (Γ : Type) [Group Γ] [MulAction Γ X] (x : X) :=
  (show (orbit π Γ x).Nonempty from ⟨_,(1 : Γ),rfl⟩).some

def selected (Γ : Type) [Group Γ] [MulAction Γ X] (x : X) := π x = choosePart π Γ x

theorem choose_eq {x y : X} (e : orbit π Γ x = orbit π Γ y) :
    choosePart π Γ x = choosePart π Γ y := by
  unfold choosePart
  congr 1

theorem choose_smul (g : Γ) (x : X) : choosePart π Γ (g • x) = choosePart π Γ x := by
  apply choose_eq
  ext b
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a*g,by dsimp only; rw [mul_smul]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a*g⁻¹,by dsimp only; rw [smul_smul,inv_mul_cancel_right]⟩

theorem reaches (Γ : Type) [Group Γ] [MulAction Γ X] (x : X) :
    ∃ g : Γ, selected π Γ (g • x) := by
  have a : choosePart π Γ x ∈ orbit π Γ x :=
    (show (orbit π Γ x).Nonempty from ⟨_,(1 : Γ),rfl⟩).some_mem
  obtain ⟨g,hg⟩ := a
  exact ⟨g,hg.trans (choose_smul π g x).symm⟩

end JSP1038.Window
#print axioms JSP1038.Window.reaches
