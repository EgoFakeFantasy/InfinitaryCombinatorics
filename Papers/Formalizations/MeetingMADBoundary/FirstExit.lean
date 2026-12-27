import Formalizations.MeetingMADBoundary.FiniteFork

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.MADTheory InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.Forcing

/-- Actual cuts are determined by the strict history, never by a later
continuation. -/
abbrev CutSystem (α : Type*) [Preorder α] := (t : α) → (Set.Iio t → Bool) → Set ℕ

def chosen {α : Type*} [Preorder α] (D : CutSystem α) (v : α → Bool) (t : α) : Set ℕ :=
  if v t = true then D t (fun i => v i.val) else (D t (fun i => v i.val))ᶜ

theorem chosen_agree {α : Type*} [Preorder α] (D : CutSystem α) {v w : α → Bool}
    {t : α} (h : ∀ i < t, v i = w i) (ht : v t = w t) :
    chosen D v t = chosen D w t := by
  have hp : (fun i : Set.Iio t => v i.val) = fun i : Set.Iio t => w i.val :=
    funext fun i => h i.val i.property
  simp [chosen, hp, ht]

theorem chosen_opposite {α : Type*} [Preorder α] (D : CutSystem α) {v w : α → Bool}
    {t : α} (h : ∀ i < t, v i = w i) (ht : v t ≠ w t) :
    Disjoint (chosen D v t) (chosen D w t) := by
  have hp : (fun i : Set.Iio t => v i.val) = fun i : Set.Iio t => w i.val :=
    funext fun i => h i.val i.property
  cases hv : v t <;> cases hw : w t
  · exact (ht (hv.trans hw.symm)).elim
  · simp [chosen,hv,hw,hp]
    exact Set.disjoint_left.mpr (fun _ hx hy => hx hy)
  · simp [chosen,hv,hw,hp]
    exact Set.disjoint_left.mpr (fun _ hx hy => hy hx)
  · exact (ht (hv.trans hw.symm)).elim

namespace Label
variable {α : Type*} [LinearOrder α]

def FirstDisagree (l r : Label α) (t : α) : Prop :=
  t < l.stop ∧ t < r.stop ∧ l.bit t ≠ r.bit t ∧
    ∀ i < t, l.bit i = r.bit i

theorem first_disagree_of_incompatible [WellFoundedLT α] {l r : Label α}
    (h : ¬ Compatible l r) : ∃ t, FirstDisagree l r t := by
  classical
  let S : Set α := {t | t < l.stop ∧ t < r.stop ∧ l.bit t ≠ r.bit t}
  have hn : S.Nonempty := by
    by_contra hn
    have he : ∀ i < l.stop, i < r.stop → l.bit i = r.bit i := by
      intro i hl hr
      by_contra hne
      exact hn ⟨i,hl,hr,hne⟩
    rcases le_total l.stop r.stop with hle | hle
    · exact h (Or.inl ⟨hle,fun i hi => he i hi (hi.trans_le hle)⟩)
    · exact h (Or.inr ⟨hle,fun i hi => (he i (hi.trans_le hle) hi).symm⟩)
  let t := wellFounded_lt.min S hn
  have ht := wellFounded_lt.min_mem S hn
  refine ⟨t,ht.1,ht.2.1,ht.2.2,?_⟩
  intro i hi
  by_contra hne
  exact wellFounded_lt.not_lt_min S (show i ∈ S from
    ⟨hi.trans ht.1,hi.trans ht.2.1,hne⟩) hi

end Label

/-- A completed finite-fork search, with actual cut values, actual split
coordinates, and a recorded constant nofork segment before each split.
Every terminal label has a literal private selected side and follows all
its earlier selected sides modulo finite. -/
structure ActualForkTree (α : Type*) [LinearOrder α] (E : Set (Set ℕ)) where
  cut : CutSystem α
  held : List Bool → Set ℕ
  history : List Bool → Label α
  terminal : E → Label α
  root_stop_le : ∀ t, (history []).stop ≤ t
  positive : ∀ s, ¬ InIdeal E (held s)
  child_subset : ∀ b s, held (b :: s) ⊆ held s
  child_prefix : ∀ b s, Label.Prefix (history s) (history (b :: s))
  splitAt : List Bool → α
  start_le_split : ∀ s, (history s).stop ≤ splitAt s
  split_in_child : ∀ b s, splitAt s < (history (b :: s)).stop
  child_ends : ∀ b s t, t < (history (b :: s)).stop → t ≤ splitAt s
  child_bit : ∀ b s, (history (b :: s)).bit (splitAt s) = b
  literal_split : ∀ b s, held (b :: s) ⊆ chosen cut (history (b :: s)).bit (splitAt s)
  nofork_small : ∀ b s t, (history s).stop ≤ t → t < splitAt s →
    InIdeal E (held s \ chosen cut (history (b :: s)).bit t)
  terminal_private : ∀ a : E, ∃ t < (terminal a).stop, chosen cut (terminal a).bit t = a.val
  terminal_follows : ∀ a : E, ∀ t < (terminal a).stop,
    AlmostSubset a.val (chosen cut (terminal a).bit t)

namespace ActualForkTree
variable {α : Type*} [LinearOrder α] {E : Set (Set ℕ)} (T : ActualForkTree α E)

theorem held_opposite_small (s : List Bool) {t : α} (ht : t < (T.history s).stop) :
    InIdeal E (T.held s \ chosen T.cut (T.history s).bit t) := by
  induction s with
  | nil => exact ((not_lt_of_ge (T.root_stop_le t)) ht).elim
  | cons b s ih =>
    by_cases h : t < (T.history s).stop
    · have he := chosen_agree T.cut
        (fun i hi => (T.child_prefix b s).2 i (hi.trans h))
        ((T.child_prefix b s).2 t h)
      rw [← he]
      exact (ih h).mono (sdiff_subset_sdiff_left (T.child_subset b s))
    · rcases lt_or_eq_of_le (T.child_ends b s t ht) with hlt | rfl
      · exact (T.nofork_small b s t (le_of_not_gt h) hlt).mono
          (sdiff_subset_sdiff_left (T.child_subset b s))
      · apply inIdeal_of_finite E
        exact finite_empty.subset (fun _ hm => (hm.2 (T.literal_split b s hm.1)).elim)

theorem terminal_not_prefix (a : E) (s : List Bool) :
    ¬ Label.Prefix (T.terminal a) (T.history s) := by
  intro hp
  obtain ⟨t,ht,he⟩ := T.terminal_private a
  have he' := chosen_agree T.cut (fun i hi => hp.2 i (hi.trans ht)) (hp.2 t ht)
  have hn := T.held_opposite_small s (ht.trans_le hp.1)
  rw [← he',he] at hn
  apply T.positive s
  exact (hn.union (inIdeal_of_mem a.property)).mono (fun x hx => by
    by_cases he : x ∈ a.val
    · exact Or.inr he
    · exact Or.inl ⟨hx,he⟩)

theorem child_incompatible (s : List Bool) :
    ¬ Label.Compatible (T.history (false :: s)) (T.history (true :: s)) := by
  rintro (h | h)
  · have he := h.2 (T.splitAt s) (T.split_in_child false s)
    rw [T.child_bit,T.child_bit] at he
    exact Bool.noConfusion he
  · have he := h.2 (T.splitAt s) (T.split_in_child true s)
    rw [T.child_bit,T.child_bit] at he
    exact Bool.noConfusion he

def core : ForkTree (α := α) E where
  held := T.held
  history := T.history
  terminal := T.terminal
  positive := T.positive
  child_subset := T.child_subset
  child_prefix := T.child_prefix
  child_incompatible := T.child_incompatible
  terminal_not_prefix := T.terminal_not_prefix

/-- Exactly the actors first disagreeing during this constant held
domain's nofork segment, counting either actual continuation. The
genuine split coordinate itself is not charged. -/
def cohort (s : List Bool) : Set (Set ℕ) :=
  {a | ∃ ha : a ∈ E, (T.held s ∩ a).Infinite ∧
    ∃ b : Bool, ∃ t : α, (T.history s).stop ≤ t ∧ t < T.splitAt s ∧
      Label.FirstDisagree (T.history (b :: s)) (T.terminal ⟨a,ha⟩) t}

def support : Set (Set ℕ) := ⋃ s : List Bool, T.cohort s

theorem support_subset : T.support ⊆ E := by
  intro a ha
  obtain ⟨s,hs⟩ := mem_iUnion.mp ha
  obtain ⟨he,_,_⟩ := hs
  exact he

theorem support_small (h : ∀ s, #(T.cohort s) < boundingNumber) :
    #T.support < boundingNumber := by
  apply SmallUnions.belowCofinality
  · exact ((Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable (List Bool))).trans_lt
      aleph0_lt_boundingNumber).trans_le boundingNumber_regular.2
  · exact aleph0_lt_boundingNumber.le
  · exact h

/-- An infinite trace after first disagreement must have exited in a
true nofork segment; disagreement at a genuine fork is impossible by
literal containment in the opposite selected side. -/
theorem charge_first_disagreement (a : E) (s : List Bool) {t : α}
    (hd : Label.FirstDisagree (T.history s) (T.terminal a) t)
    (hi : (T.held s ∩ a.val).Infinite) : a.val ∈ T.support := by
  induction s with
  | nil => exact ((not_lt_of_ge (T.root_stop_le t)) hd.1).elim
  | cons b s ih =>
    by_cases ht : t < (T.history s).stop
    · apply ih
      · refine ⟨ht,hd.2.1,?_,?_⟩
        · intro he
          exact hd.2.2.1 (((T.child_prefix b s).2 t ht).symm.trans he)
        · intro i hi
          exact ((T.child_prefix b s).2 i (hi.trans ht)).trans (hd.2.2.2 i hi)
      · exact hi.mono (inter_subset_inter_left _ (T.child_subset b s))
    · rcases lt_or_eq_of_le (T.child_ends b s t hd.1) with hlt | he
      · exact mem_iUnion.mpr ⟨s,a.property,
          hi.mono (inter_subset_inter_left _ (T.child_subset b s)),
          b,t,le_of_not_gt ht,hlt,hd⟩
      · have hop := chosen_opposite T.cut hd.2.2.2 hd.2.2.1
        have hf := T.terminal_follows a t hd.2.1
        apply (hi (hf.subset ?_)).elim
        intro x hx
        refine ⟨hx.2,?_⟩
        intro h
        exact Set.disjoint_left.mp hop (he.symm ▸ T.literal_split b s hx.1) h

theorem finite_incompatible [WellFoundedLT α] (a : E) (ha : a.val ∉ T.support)
    (s : List Bool) (hi : ¬ Label.Compatible (T.history s) (T.terminal a)) :
    (T.held s ∩ a.val).Finite := by
  apply not_infinite.mp
  intro h
  obtain ⟨t,ht⟩ := Label.first_disagree_of_incompatible hi
  exact ha (T.charge_first_disagreement a s ht h)

end ActualForkTree

theorem actual_fork_unique_visits {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : Set (Set ℕ)} (ha : ADFamily E) (T : ActualForkTree α E)
    (h : ∀ s, #(T.cohort s) < boundingNumber) :
    ∃ p : List Bool → ℕ, Function.Injective p ∧ (∀ s, p s ∈ T.held s) ∧
      ∀ e ∈ E, (Sacks.visits (p ⁻¹' e)).Subsingleton :=
  fork_tree_unique_visits ha T.core T.support_subset (T.support_small h)
    (fun e he s hs => T.finite_incompatible e he s hs)

end Formalizations.MeetingMADBoundary
