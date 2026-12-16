import InfinitaryCombinatorics.Forcing.PrefixNames
import InfinitaryCombinatorics.Forcing.SmallSplitting

/-! Laver trees. Only the part at and above the stem is stored. Lists
put the newest digit first. Every node, including the stem, splits. -/
namespace InfinitaryCombinatorics.Forcing.Laver
open Set Cardinal

abbrev Node := List ℕ

structure Poset where
  stem : Node
  tree : Set Node
  root : stem ∈ tree
  trunk : ∀ {s}, s ∈ tree → stem <:+ s
  down : ∀ {s t}, t ∈ tree → s <:+ t → stem <:+ s → s ∈ tree
  split : ∀ s ∈ tree, {i : ℕ | i :: s ∈ tree}.Infinite

instance : Preorder Poset where
  le p q := p.tree ⊆ q.tree
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Set.Subset.trans h k

instance : Nonempty Poset :=
  ⟨⟨[],univ,mem_univ _,fun _ => List.nil_suffix,fun _ _ _ => mem_univ _,
    fun _ _ => infinite_univ⟩⟩

abbrev Algebra := Completion Poset
variable {p q : Poset} {s t : Node}

theorem size : #Poset ≤ 𝔠 := by
  refine (mk_le_of_injective (f := Poset.tree) ?_).trans ?_
  · intro p q e
    have eq := (p.trunk (e.symm ▸ q.root : q.stem ∈ p.tree)).eq_of_length_le
      (q.trunk (e ▸ p.root : p.stem ∈ q.tree)).length_le
    cases p
    cases q
    simp only at e eq
    cases e
    cases eq
    rfl
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left (by norm_num) (mk_le_aleph0_iff.mpr inferInstance)

theorem mem (l : q ≤ p) (h : s ∈ q.tree) : s ∈ p.tree := (show q.tree ⊆ p.tree from l) h

theorem longer (l : q ≤ p) : p.stem <:+ q.stem := p.trunk (mem l q.root)

def cut (p : Poset) (s : Node) (h : s ∈ p.tree) : Poset where
  stem := s
  tree := {t | t ∈ p.tree ∧ s <:+ t}
  root := ⟨h,List.suffix_refl _⟩
  trunk ht := ht.2
  down ht l e := ⟨p.down ht.1 l ((p.trunk h).trans e),e⟩
  split t ht := (p.split t ht.1).mono fun i hi =>
    ⟨hi,ht.2.trans (List.suffix_cons i t)⟩

theorem cut_le (h : s ∈ p.tree) : cut p s h ≤ p :=
  show (cut p s h).tree ⊆ p.tree from fun _ ht => ht.1

theorem extend (p : Poset) (n : ℕ) : ∃ q ≤ p, n < q.stem.length := by
  suffices ∀ k, ∃ s ∈ p.tree, k ≤ s.length by
    obtain ⟨s,h,l⟩ := this (n+1)
    exact ⟨cut p s h,cut_le h,l⟩
  intro k
  induction k with
  | zero => exact ⟨p.stem,p.root,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨s,hs,l⟩ := ih
    obtain ⟨i,hi⟩ := (p.split s hs).nonempty
    exact ⟨i :: s,hi,Nat.succ_le_succ l⟩

/-- Prune away nodes outside a hereditary constraint, starting at the stem. -/
def prune (p : Poset) (P : Node → Prop) (start : P p.stem)
    (many : ∀ s ∈ p.tree, P s → {i : ℕ | i :: s ∈ p.tree ∧ P (i :: s)}.Infinite) :
    Poset where
  stem := p.stem
  tree := {t | t ∈ p.tree ∧ ∀ s, p.stem <:+ s → s <:+ t → P s}
  root := ⟨p.root,fun s a b => (a.eq_of_length_le b.length_le) ▸ start⟩
  trunk ht := p.trunk ht.1
  down ht l e := ⟨p.down ht.1 l e,fun s a b => ht.2 s a (b.trans l)⟩
  split t ht := by
    refine (many t ht.1 (ht.2 t (p.trunk ht.1) (List.suffix_refl _))).mono ?_
    intro i hi
    refine ⟨hi.1,fun s a b => ?_⟩
    rcases List.suffix_cons_iff.mp b with rfl | l
    · exact hi.2
    · exact ht.2 s a l

end InfinitaryCombinatorics.Forcing.Laver
