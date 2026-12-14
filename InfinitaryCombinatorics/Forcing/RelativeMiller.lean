import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.SplitNames
import InfinitaryCombinatorics.Forcing.MadMiller

/-! Miller forcing over the completion of an arbitrary first order.
As in MadMiller, lists store the last digit first. A condition names a
tree with a distinguished node. Only its cone above that node matters.
Every possible node above the stem must extend to a node with infinitely
many successors, with the witnesses allowed to depend on the first generic. -/
namespace InfinitaryCombinatorics.Forcing.RelativeMiller
open Set

variable {P : Type} [Preorder P]

structure Stage (P : Type) [Preorder P] where
  base : P
  stem : List ℕ
  tree : List ℕ → Completion P
  root : cone base ≤ tree stem
  down : ∀ {s t}, s <:+ t → tree t ≤ tree s
  split : ∀ s, stem <:+ s → cone base ⊓ tree s ≤
    ⨆ t, ⨆ _ : s <:+ t, tree t ⊓ infiniteValue (fun n => tree (n :: t))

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

/-- Every ground superperfect tree is available as a check name. -/
noncomputable def ground (b : P) (T : MadMiller.Poset) : Stage P := by
  classical
  let A (s) : Completion P := if s ∈ T.tree then ⊤ else ⊥
  refine ⟨b,[],A,by simp [A,T.root],?_,?_⟩
  · intro s t h
    by_cases m : t ∈ T.tree
    · simp [A,m,T.down m h]
    simp [A,m]
  intro s _
  by_cases hs : s ∈ T.tree
  · obtain ⟨t,ht,l,inf⟩ := T.split s hs
    refine le_iSup_of_le t (le_iSup_of_le l (le_inf (by simp [A,ht]) ?_))
    refine le_iInf fun k => ?_
    obtain ⟨n,hn,gt⟩ := inf.exists_gt k
    exact le_iSup_of_le n (le_iSup_of_le gt.le (by
      change n :: t ∈ T.tree at hn
      simp [A,hn]))
  exact (inf_le_right.trans (show A s ≤ ⊥ from (if_neg hs).le)).trans bot_le

theorem projection : IsProjection (Stage.base (P := P)) where
  mono _ _ h := h.1
  dense b := ⟨ground b (Classical.arbitrary _),le_rfl⟩
  lift p _ l := ⟨_,cut_le l (List.suffix_refl _) ((cone_mono l).trans p.root),le_rfl⟩

theorem split_above (p : Stage P) :
    ∃ b ≤ p.base, ∃ t, p.stem <:+ t ∧
      cone b ≤ infiniteValue (fun n => p.tree (n :: t)) := by
  have h := p.split p.stem (List.suffix_refl _)
  have full := (le_inf le_rfl p.root).trans h
  obtain ⟨r,l,t,a⟩ := cone_le_iSup_iff.mp full p.base le_rfl
  have ext : p.stem <:+ t := by
    by_contra no
    exact cone_pos r (bot_unique (a.trans (iSup_le fun e => (no e).elim)))
  exact ⟨r,l,t,ext,a.trans (iSup_le fun _ => inf_le_right)⟩

theorem child {p : Stage P} {t : List ℕ} {b : P}
    (h : cone b ≤ infiniteValue (fun n => p.tree (n :: t))) (k : ℕ) :
    ∃ c ≤ b, ∃ i ≥ k, cone c ≤ p.tree (i :: t) := by
  obtain ⟨c,l,i,hi⟩ := cone_le_iSup_iff.mp (h.trans (iInf_le _ k)) b le_rfl
  have ki : k ≤ i := by
    by_contra no
    exact cone_pos c (bot_unique (hi.trans (iSup_le fun e => (no e).elim)))
  exact ⟨c,l,i,ki,hi.trans (iSup_le fun _ => le_rfl)⟩

theorem long_stem (p : Stage P) (n : ℕ) : ∃ q ≤ p, n ≤ q.stem.length := by
  induction n with
  | zero => exact ⟨p,le_rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨q,l,nq⟩ := ih
    obtain ⟨b,bq,t,qt,h⟩ := split_above q
    obtain ⟨c,cb,i,_,hi⟩ := child (p := q) h 0
    exact ⟨_,(cut_le (cb.trans bq) (qt.trans (List.suffix_cons _ _)) hi).trans l,
      Nat.succ_le_succ (nq.trans qt.length_le)⟩

end InfinitaryCombinatorics.Forcing.RelativeMiller
