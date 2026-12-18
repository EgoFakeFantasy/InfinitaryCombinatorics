import InfinitaryCombinatorics.Invariants.TowerSelection

/-!
# Partial selectors for products of finite sets

Flattening the fibres gives one countable set. The projection of an
infinite pseudointersection is still infinite because each fibre is finite.
This is the combinatorial content of Ulrich, Lemma 4.4, with an additional
version for centered families.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I : Type} {X : ℕ → Type}
  {s : Set ℕ}

/-- A finite vertical section over each point of the support. -/
def rows (s : Set ℕ) (P : ∀ n, X n → Prop) : Set (Σ n, X n) :=
  {z | z.1 ∈ s ∧ P z.1 z.2}

private theorem thin [∀ n, Finite (X n)] (h : s.Finite) :
    {z : Σ n, X n | z.1 ∈ s}.Finite := by
  have small (n : ℕ) : (range (Sigma.mk (β := X) n)).Finite := finite_range _
  apply (h.biUnion (fun n _ => small n)).subset
  rintro ⟨n,x⟩ hn
  exact mem_iUnion₂.mpr ⟨n,hn,x,rfl⟩

private theorem many (hs : s.Infinite) (P : ∀ n, X n → Prop)
    (ok : ∀ᶠ n in along s, ∃ x, P n x) : (rows s P).Infinite := by
  apply Set.Infinite.of_image Sigma.fst
  apply AlmostSubset.infinite _ hs
  apply (along_iff.mp ok).subset
  rintro n ⟨hn,no⟩
  refine ⟨hn,?_⟩
  rintro ⟨x,hx⟩
  exact no ⟨⟨n,x⟩,⟨hn,hx⟩,rfl⟩

variable [∀ n, Finite (X n)]

private theorem rows_down {P Q : ∀ n, X n → Prop}
    (h : ∀ᶠ n in along s, ∀ x, Q n x → P n x) :
    AlmostSubset (rows s Q) (rows s P) := by
  apply (thin (X := X) (along_iff.mp h)).subset
  rintro ⟨n,x⟩ ⟨⟨hn,hx⟩,no⟩
  exact ⟨hn,fun all => no ⟨hn,all x hx⟩⟩

variable [∀ n, Nonempty (X n)]

private theorem read [Nonempty I] {B : Set (Σ n, X n)}
    (P : I → ∀ n, X n → Prop) (hb : B.Infinite)
    (sub : ∀ i, AlmostSubset B (rows s (P i))) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧
      ∃ x : ∀ n, X n, ∀ i, ∀ᶠ n in along t, P i n (x n) := by
  let t := Sigma.fst '' B
  have ht : t.Infinite := by
    intro fin
    exact hb ((thin (X := X) fin).subset fun z hz => mem_image_of_mem _ hz)
  have exists_x (n) : ∃ x : X n, n ∈ t → (⟨n,x⟩ : Σ n, X n) ∈ B := by
    by_cases hn : n ∈ t
    · obtain ⟨⟨m,x⟩,hx,rfl⟩ := hn
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary _,fun h => (hn h).elim⟩
  choose x hx using exists_x
  have good (i) : ∀ᶠ n in along t, n ∈ s ∧ P i n (x n) := by
    apply along_iff.mpr
    apply ((sub i).image Sigma.fst).subset
    rintro n ⟨hn,no⟩
    exact ⟨⟨n,x n⟩,⟨hx n hn,no⟩,rfl⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨t,ht,along_iff.mp ((good i).mono fun _ h => h.1),x,
    fun j => (good j).mono fun _ h => h.2⟩

/-- A decreasing sequence of finite constraints of length below 𝔱 has
a partial selector, simultaneously eventual for every constraint. -/
theorem chain_select [Nonempty I] [LinearOrder I] [WellFoundedLT I]
    (hi : #I < towerNumber) (hs : s.Infinite) (P : I → ∀ n, X n → Prop)
    (ok : ∀ i, ∀ᶠ n in along s, ∃ x, P i n x)
    (down : ∀ i j, i < j → ∀ᶠ n in along s, ∀ x, P j n x → P i n x) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧
      ∃ x : ∀ n, X n, ∀ i, ∀ᶠ n in along t, P i n (x n) := by
  obtain ⟨B,hb,sub⟩ := countable_chain hi (fun i => rows s (P i))
    (fun i => many hs _ (ok i)) (fun i j h => rows_down (down i j h))
  exact read P hb sub

/-- Below 𝔭 only eventual consistency of each finite collection is
needed. The base condition remains present for an empty collection. -/
theorem finite_select (hi : #I < pseudoIntersectionNumber) (hs : s.Infinite)
    (Q : ∀ n, X n → Prop) (P : I → ∀ n, X n → Prop)
    (ok : ∀ u : Finset I, ∀ᶠ n in along s, ∃ x, Q n x ∧ ∀ i ∈ u, P i n x) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧ ∃ x : ∀ n, X n,
      (∀ᶠ n in along t, Q n (x n)) ∧ ∀ i, ∀ᶠ n in along t, P i n (x n) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    have step (n) : ∃ x : X n, (∃ y, Q n y) → Q n x := by
      by_cases hy : ∃ y, Q n y
      · exact ⟨hy.choose,fun _ => hy.choose_spec⟩
      exact ⟨Classical.arbitrary _,fun bad => (hy bad).elim⟩
    choose x hx using step
    exact ⟨s,hs,.refl _,x,(ok ∅).mono fun n a =>
      hx n (a.imp fun _ h => h.1),fun i => isEmptyElim i⟩
  | inr h =>
    let R : I → ∀ n, X n → Prop := fun i n x => Q n x ∧ P i n x
    have inf (u : Finset I) : {z | ∀ i ∈ u, z ∈ rows s (R i)}.Infinite := by
      apply (many hs (fun n x => Q n x ∧ ∀ i ∈ u, P i n x) (ok u)).mono
      exact fun _ a i hi => ⟨a.1,a.2.1,a.2.2 i hi⟩
    obtain ⟨B,hb,sub⟩ := countable_centered hi _ inf
    obtain ⟨t,ht,le,x,all⟩ := read R hb sub
    obtain ⟨i⟩ := h
    exact ⟨t,ht,le,x,(all i).mono fun _ a => a.1,fun j => (all j).mono fun _ a => a.2⟩

end FiniteSelection
end InfinitaryCombinatorics.Invariants
