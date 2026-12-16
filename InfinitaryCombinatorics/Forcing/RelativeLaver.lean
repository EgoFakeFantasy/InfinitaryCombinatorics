import InfinitaryCombinatorics.Forcing.RelativePrefix
import InfinitaryCombinatorics.Forcing.SplitNames

/-! Laver forcing above an arbitrary preorder. The tree is a Boolean
name. Its immediate successors are unbounded on each region where the
node is present. Lists store the newest digit first. -/
namespace InfinitaryCombinatorics.Forcing.RelativeLaver
open Invariants

variable {P : Type} [Preorder P]

structure Stage (P : Type) [Preorder P] where
  base : P
  stem : List ℕ
  tree : List ℕ → Completion P
  root : cone base ≤ tree stem
  down : ∀ {s t}, s <:+ t → tree t ≤ tree s
  split : ∀ s, stem <:+ s → cone base ⊓ tree s ≤
    infiniteValue (fun n => tree (n :: s))

instance : Preorder (Stage P) where
  le q p := q.base ≤ p.base ∧ p.stem <:+ q.stem ∧
    ∀ t, q.stem <:+ t → cone q.base ⊓ q.tree t ≤ p.tree t
  le_refl _ := ⟨le_rfl,List.suffix_refl _,fun _ _ => inf_le_right⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,g.2.1.trans h.2.1,fun t ht =>
    (le_inf (inf_le_left.trans (cone_mono h.1)) (h.2.2 t ht)).trans
      (g.2.2 t (h.2.1.trans ht))⟩

def cut (p : Stage P) (b : P) (l : b ≤ p.base) (s : List ℕ)
    (ext : p.stem <:+ s) (mem : cone b ≤ p.tree s) : Stage P where
  base := b
  stem := s
  tree := p.tree
  root := mem
  down := p.down
  split _ e := (inf_le_inf_right _ (cone_mono l)).trans (p.split _ (ext.trans e))

theorem cut_le {p : Stage P} {b : P} {s : List ℕ} (l : b ≤ p.base)
    (ext : p.stem <:+ s) (mem : cone b ≤ p.tree s) : cut p b l s ext mem ≤ p :=
  ⟨l,ext,fun _ _ => inf_le_right⟩

theorem projection : IsProjection (Stage.base (P := P)) where
  mono _ _ h := h.1
  dense b := by
    refine ⟨⟨b,[],fun _ => ⊤,le_top,fun _ => le_rfl,?_⟩,le_rfl⟩
    exact fun _ _ => le_iInf fun k => le_iSup_of_le k (le_iSup_of_le le_rfl le_top)
  lift p _ l := ⟨_,cut_le l (List.suffix_refl _) ((cone_mono l).trans p.root),le_rfl⟩

theorem extend (p : Stage P) (n : ℕ) : ∃ q ≤ p, n < q.stem.length := by
  suffices ∀ k : ℕ, ∃ q ≤ p, k ≤ q.stem.length from this (n+1)
  intro k
  induction k with
  | zero => exact ⟨p,le_rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨q,l,nq⟩ := ih
    have full := (le_inf le_rfl q.root).trans (q.split q.stem (List.suffix_refl _))
    obtain ⟨b,bq,i,a⟩ := cone_le_iSup_iff.mp (full.trans (iInf_le _ 0)) q.base le_rfl
    have mem : cone b ≤ q.tree (i :: q.stem) := a.trans (iSup_le fun _ => le_rfl)
    exact ⟨_,(cut_le bq (List.suffix_cons _ _) mem).trans l,Nat.succ_le_succ nq⟩

def digit (p : Stage P) (n : ℕ) (h : n < p.stem.length) : ℕ :=
  p.stem.reverse[n]'(by simpa using h)

noncomputable def real : ℕ → ℕ → Completion (Stage P) :=
  PrefixNames.generic (D := fun _ => ℕ) (fun p : Stage P => p.stem.length) digit

theorem stable : PrefixNames.EndExtends (D := fun _ => ℕ)
    (fun p : Stage P => p.stem.length) digit := by
  intro p q l
  refine ⟨l.2.1.length_le,fun n h _ => ?_⟩
  exact (l.2.1.reverse.getElem (i := n) (by simpa using h)).symm

theorem partition : PartitionName (real (P := P)) :=
  PrefixNames.partition _ _ stable extend

end InfinitaryCombinatorics.Forcing.RelativeLaver
