import InfinitaryCombinatorics.Principles.Trees

/-! Martin's axiom in the directed-set presentation. Stronger conditions
are on the right. The carrier P need not exhaust the ambient set N. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X Y : Type u}

def MartinFor (X N : Type u) : Prop :=
  ∀ (P : Set N) (r : N → N → Prop), P.Nonempty →
    (∀ p ∈ P, r p p) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ t ∈ P, r p q → r q t → r p t) →
    (∀ p ∈ P, ∀ q ∈ P, r p q → r q p → p = q) →
    (∀ A ⊆ P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ t ∈ P, r p t ∧ r q t) → A.Countable) →
    ∀ D : X → Set N, (∀ i, D i ⊆ P) → (∀ i, ∀ p ∈ P, ∃ q ∈ D i, r p q) →
    ∃ G ⊆ P, (∀ p ∈ G, ∀ q ∈ G, ∃ t ∈ G, r p t ∧ r q t) ∧
      ∀ i, (G ∩ D i).Nonempty

namespace LevelTree
variable [LinearOrder X] (T : LevelTree X Y)

def Pruned : Prop := ∀ i j, i < j → ∀ x ∈ T.level i, ∃ y, T.rel i x j y

/-- Force with nodes, meeting the dense set above each countable level.
A common extension of two conditions makes their predecessors coherent. -/
theorem branch_of_martin [NoMaxOrder X] (hsize : #X = ℵ₁) (h : MartinFor X (X × Y))
    (ht : T.IsTree) (hp : T.Pruned) (hc : T.ChainCondition) : ∃ b, T.Branch b := by
  classical
  let P : Set (X × Y) := {p | p.2 ∈ T.level p.1}
  let r := fun p q : X × Y => p = q ∨ T.rel p.1 p.2 q.1 q.2
  let D := fun i : X => {q : X × Y | q ∈ P ∧ i < q.1}
  obtain ⟨i⟩ := mk_ne_zero_iff.mp (show #X ≠ 0 by rw [hsize]; exact (aleph0_pos.trans aleph0_lt_aleph_one).ne')
  obtain ⟨y,hy⟩ := ht.1 i
  have cc : ∀ A ⊆ P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ t ∈ P, r p t ∧ r q t) →
      A.Countable := by
    intro A ha hA
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff, ← hsize]
    apply hc
    refine ⟨fun _ h' => ha h', ?_⟩
    intro p hp' q hq he
    have hne : p ≠ q := by
      rintro rfl
      exact lt_irrefl _ (T.valid he).1
    exact hA p hp' q hq hne ⟨q,ha hq,Or.inr he,Or.inl rfl⟩
  have dense (j : X) (p) (hm : p ∈ P) : ∃ q ∈ D j, r p q := by
    obtain ⟨k,hk⟩ := exists_gt (max j p.1)
    obtain ⟨z,hz⟩ := hp p.1 k ((le_max_right _ _).trans_lt hk) p.2 hm
    exact ⟨(k,z),⟨(T.valid hz).2.2,(le_max_left _ _).trans_lt hk⟩,Or.inr hz⟩
  have trans : ∀ p ∈ P, ∀ q ∈ P, ∀ t ∈ P, r p q → r q t → r p t := by
    rintro p _ q _ t _ (rfl | h₁) h₂
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (T.trans h₁ h₂)
  have antisymm : ∀ p ∈ P, ∀ q ∈ P, r p q → r q p → p = q := by
    rintro p _ q _ (he | h₁) (he' | h₂)
    · exact he
    · exact he
    · exact he'.symm
    · exact ((T.valid h₁).1.not_ge (T.valid h₂).1.le).elim
  obtain ⟨G,_,hg,hmeet⟩ := h P r ⟨(i,y),hy⟩ (fun _ _ => Or.inl rfl)
    trans antisymm cc D (fun _ _ h' => h'.1) dense
  choose p hG hD using hmeet
  choose b hb using fun j => (T.pred (hD j).2 (hD j).1).exists
  have lift (j) (t) (hr : r (p j) t) : T.rel j (b j) t.1 t.2 := by
    rcases hr with rfl | hr
    · exact hb j
    · exact T.trans (hb j) hr
  refine ⟨b,fun j => (T.valid (hb j)).2.1,?_⟩
  intro j k hjk
  obtain ⟨t,_,h₁,h₂⟩ := hg _ (hG j) _ (hG k)
  exact T.comparable (lift j t h₁) (lift k t h₂) hjk

theorem not_suslin_of_martin [NoMaxOrder X] (hsize : #X = ℵ₁) (h : MartinFor X (X × Y))
    (hp : T.Pruned) : ¬ T.Suslin :=
  fun hs => hs.1.2 (T.branch_of_martin hsize h hs.1.1 hp hs.2)

end LevelTree
end InfinitaryCombinatorics
