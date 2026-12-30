import JSP1038.Flath

/-! Assemble the extracted algebraic steps of Flath factorisation.
The reference lines are obtained from local multiplicity at most one and
a nonzero global vector. Compare gln Factorisation.lean, lines 153–174.
This module works before any arithmetic specialisation. -/
noncomputable section
namespace JSP1038.Flath
open Filter PiTensorProduct Module
open scoped TensorProduct Classical
set_option maxHeartbeats 1800000
variable {ι X : Type} {O Y : ι → Type} [AddCommGroup X] [Module ℂ X]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
  {a : ∀ i, O i → End ℂ X} {b : ∀ i, O i → End ℂ (Y i)}
  {K : ∀ i, Set (O i)}

def Fixes {U V : Type} [AddCommGroup V] [Module ℂ V]
    (d : U → End ℂ V) (S : Set U) (v : V) := ∀ k ∈ S, d k v = v

def Line (b : ∀ i, O i → End ℂ (Y i)) (K : ∀ i, Set (O i)) (e : ∀ i, Y i) :=
  ∀ᶠ i in cofinite, e i ≠ 0 ∧ ∀ y, Fixes (b i) (K i) y ↔ ∃ c : ℂ, y = c • e i

theorem reference (ha : Joint a) (hb : ∀ i, Simple (b i)) (occ : ∀ i, Occurs (b i) (a i))
    (uniq : ∀ᶠ i in cofinite, ∀ u v, Fixes (b i) (K i) u → Fixes (b i) (K i) v →
      u ≠ 0 → ∃ c : ℂ, v = c • u)
    (smooth : ∀ x, ∀ᶠ i in cofinite, Fixes (a i) (K i) x) : ∃ e, Line b K e := by
  have : Nontrivial X := ha.2.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  have each (i : ι) : ∃ u, u ≠ 0 ∧ (Fixes (a i) (K i) x → Fixes (b i) (K i) u) := by
    obtain ⟨J,E,hE⟩ := isotypic ι X (Y i) O a i (b i) ha (hb i) (occ i)
    obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp (show E x ≠ 0 from (E.map_ne_zero_iff).mpr hx)
    refine ⟨E x j,hj,fun h k hk => ?_⟩
    rw [← hE, h k hk]
  choose e he using each
  refine ⟨e,?_⟩
  filter_upwards [uniq,smooth x] with i hu hi
  have fi := (he i).2 hi
  refine ⟨(he i).1,fun v => ⟨fun hv => hu _ _ fi hv (he i).1,?_⟩⟩
  rintro ⟨c,rfl⟩ k hk
  rw [map_smul,fi k hk]

theorem factor (ha : Joint a) (hb : ∀ i, Simple (b i))
    (scalar : ∀ i, Schur (b i) ∨ Module.rank ℂ (Y i) ≤ Cardinal.aleph0)
    (occ : ∀ i, Occurs (b i) (a i))
    (smooth : ∀ x, ∀ᶠ i in cofinite, Fixes (a i) (K i) x)
    {e : ∀ i, Y i} (line : Line b K e) :
    ∃ m : MultilinearMap ℂ Y X,
      (∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y)) ∧
      ∃ E : restricted e ≃ₗ[ℂ] X, ∀ t, E t = lift m t.val := by
  have hs : ∀ i, Simple (b i) ∧ Schur (b i) :=
    fun i => ⟨hb i,(scalar i).elim id (dixmier _ _ _ (hb i))⟩
  obtain ⟨x,e',hx,agree,f⟩ := asPure density isotypic ι X O Y a b e ha hs occ K
    (line.mono fun i h y hy => (h.2 y).mp hy) smooth
  obtain ⟨m,hm,act⟩ := build ι X O Y a b e' ha hs x hx f
  obtain ⟨onto,inj⟩ := asBijective density ι X O Y a b e' ha hs m (hm ▸ hx) act
  rw [restricted_congr agree] at onto inj
  let L := (lift m).comp (restricted e).subtype
  have bi : Function.Bijective L := by
    constructor
    · intro u v h
      exact Subtype.ext (sub_eq_zero.mp (inj _ ((restricted e).sub_mem u.2 v.2)
        (by rw [map_sub]; exact sub_eq_zero.mpr h)))
    · intro v
      have hv : v ∈ (restricted e).map (lift m) := by rw [onto]; trivial
      obtain ⟨t,ht,eq⟩ := hv
      exact ⟨⟨t,ht⟩,eq⟩
  exact ⟨m,act,LinearEquiv.ofBijective L bi,fun _ => rfl⟩

/-- Each coordinate is either a local operator or the identity, as at infinity
for finite adelic translations. -/
def Compatible (a : ∀ i, O i → End ℂ X) (b : ∀ i, O i → End ℂ (Y i))
    (A : ι → End ℂ X) (B : ∀ i, End ℂ (Y i)) :=
  ∀ i, (A i = 1 ∧ B i = 1) ∨ ∃ o, A i = a i o ∧ B i = b i o

/-- Eventually every sufficiently large finite partial product has the given
action on x. This is the part supplied by finite adelic smoothness in gln. -/
def Approximates (A : ι → End ℂ X) (T : End ℂ X) :=
  ∀ x, ∃ S : Finset ι, ∀ l : List ι, l.Nodup → (∀ i ∈ S, i ∈ l) →
    l.foldr (fun i v => A i v) x = T x

variable {A : ι → End ℂ X} {B : ∀ i, End ℂ (Y i)} {T : End ℂ X}
  {m : MultilinearMap ℂ Y X} {e : ∀ i, Y i}

theorem finite_action (act : ∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y))
    (h : Compatible a b A B) (y : ∀ i, Y i) (l : List ι) (nd : l.Nodup) :
    m (fun i => if i ∈ l then B i (y i) else y i) =
      l.foldr (fun i v => A i v) (m y) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    let z := fun j => if j ∈ l then B j (y j) else y j
    have eq : (fun j => if j ∈ i :: l then B j (y j) else y j) =
        Function.update z i (B i (z i)) := by
      funext j
      by_cases e : j = i
      · subst j; simp [z,hi]
      · simp [z,e]
    rw [eq,List.foldr_cons,← ih hl]
    change m (Function.update z i (B i (z i))) = A i (m z)
    rcases h i with ⟨ha,hb⟩ | ⟨o,ha,hb⟩
    · rw [ha,hb]; simp
    · rw [ha,hb]; exact act z i o

theorem translate (act : ∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y))
    (h : Compatible a b A B) (ap : Approximates A T)
    (tail : ∀ᶠ i in cofinite, B i (e i) = e i)
    (y : ∀ i, Y i) (hy : ∀ᶠ i in cofinite, y i = e i) :
    m (fun i => B i (y i)) = T (m y) := by
  obtain ⟨S,hS⟩ := ap (m y)
  have fin := eventually_cofinite.mp ((tail.and hy).mono fun i hi =>
    show B i (y i) = y i by rw [hi.2,hi.1])
  let l := (S ∪ fin.toFinset).toList
  have nd : l.Nodup := Finset.nodup_toList _
  have eq : (fun i => if i ∈ l then B i (y i) else y i) = fun i => B i (y i) := by
    funext i
    split
    · rfl
    · rename_i hn
      exact Eq.symm (by
        by_contra ne
        exact hn (Finset.mem_toList.mpr (Finset.mem_union_right _ (fin.mem_toFinset.mpr ne))))
  rw [← eq,finite_action act h y l nd,hS l nd
    (fun _ hi => Finset.mem_toList.mpr (Finset.mem_union_left _ hi))]

theorem assemble (ha : Joint a) (hb : ∀ i, Simple (b i))
    (scalar : ∀ i, Schur (b i) ∨ Module.rank ℂ (Y i) ≤ Cardinal.aleph0)
    (occ : ∀ i, Occurs (b i) (a i))
    (uniq : ∀ᶠ i in cofinite, ∀ u v, Fixes (b i) (K i) u → Fixes (b i) (K i) v →
      u ≠ 0 → ∃ c : ℂ, v = c • u)
    (smooth : ∀ x, ∀ᶠ i in cofinite, Fixes (a i) (K i) x) :
    ∃ e, Line b K e ∧ ∃ m : MultilinearMap ℂ Y X, (∃ E : restricted e ≃ₗ[ℂ] X,
      ∀ t, E t = lift m t.val) ∧
      (∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y)) ∧
      ∀ A B T, Compatible a b A B → Approximates A T → (∀ᶠ i in cofinite, B i (e i) = e i) →
        ∀ y, (∀ᶠ i in cofinite, y i = e i) → m (fun i => B i (y i)) = T (m y) := by
  obtain ⟨e,line⟩ := reference ha hb occ uniq smooth
  obtain ⟨m,act,E⟩ := factor ha hb scalar occ smooth line
  exact ⟨e,line,m,E,act,fun _ _ _ => translate act⟩

end JSP1038.Flath
