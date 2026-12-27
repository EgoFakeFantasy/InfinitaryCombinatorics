import Formalizations.MeetingMADBoundary.FirstExit

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.MADTheory InfinitaryCombinatorics.SetIdeal

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- The full detector is evaluated against the same completed family
and the same strict-prefix-dependent cut system at every search. -/
def FullDetector (D : CutSystem α) (E : Set (Set ℕ)) : Prop :=
  ∀ Y : Set ℕ, ¬ InIdeal E Y → ∀ v : α → Bool,
    ∃ t, ¬ InIdeal E (Y \ chosen D v t)

/-- A proper ordinal-length search state: the held domain remains
positive, and all previously traversed opposite traces are small. -/
structure SearchState (D : CutSystem α) (E : Set (Set ℕ)) where
  label : Label α
  held : Set ℕ
  positive : ¬ InIdeal E held
  old_small : ∀ t < label.stop, InIdeal E (held \ chosen D label.bit t)

/-- A successor operation amounts to taking the next strict ordinal
position. No limit-stage branch assumption is needed for finite forks. -/
structure NextPosition (α : Type*) [LinearOrder α] where
  next : α → α
  lt_next : ∀ t, t < next t
  before_next : ∀ t i, i < next t → i ≤ t

noncomputable def continueBits {D : CutSystem α} {E : Set (Set ℕ)}
    (st : SearchState D E) : α → Bool := by
  classical
  exact WellFoundedLT.fix (fun t rec =>
    if t < st.label.stop then st.label.bit t
    else if InIdeal E (st.held ∩ D t (fun i : Set.Iio t => rec i.val i.property))
      then false else true)

theorem continueBits_eq {D : CutSystem α} {E : Set (Set ℕ)}
    (st : SearchState D E) (t : α) :
    continueBits st t = (by
      classical
      exact if t < st.label.stop then st.label.bit t
      else if InIdeal E (st.held ∩ D t (fun i : Set.Iio t => continueBits st i.val))
        then false else true) := by
  classical
  unfold continueBits
  rw [WellFoundedLT.fix_eq]

theorem continue_old {D : CutSystem α} {E : Set (Set ℕ)}
    (st : SearchState D E) {t : α} (h : t < st.label.stop) :
    continueBits st t = st.label.bit t := by
  classical
  rw [continueBits_eq,ite_eq_left h]

theorem side_positive_of_opposite_small {E : Set (Set ℕ)} {Y V : Set ℕ}
    (hY : ¬ InIdeal E Y) (h : InIdeal E (Y \ V)) :
    ¬ InIdeal E (Y ∩ V) := by
  intro he
  apply hY
  exact (h.union he).mono (fun x hx => by
    by_cases h : x ∈ V
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl ⟨hx,h⟩)

theorem continue_positive {D : CutSystem α} {E : Set (Set ℕ)}
    (st : SearchState D E) (t : α) :
    ¬ InIdeal E (st.held ∩ chosen D (continueBits st) t) := by
  classical
  by_cases ht : t < st.label.stop
  · have he := chosen_agree D (fun i hi => continue_old st (hi.trans ht)) (continue_old st ht)
    rw [he]
    exact side_positive_of_opposite_small st.positive (st.old_small _ ht)
  · by_cases hc : InIdeal E (st.held ∩ D t (fun i : Set.Iio t => continueBits st i.val))
    · have hb : continueBits st t = false := by rw [continueBits_eq,ite_eq_right ht,ite_eq_left hc]
      have hsmall : InIdeal E (st.held \ chosen D (continueBits st) t) := by
        apply hc.mono
        intro x hx
        refine ⟨hx.1,?_⟩
        by_contra hn
        exact hx.2 (by simp [chosen,hb,hn])
      exact side_positive_of_opposite_small st.positive hsmall
    · have hb : continueBits st t = true := by rw [continueBits_eq,ite_eq_right ht,ite_eq_right hc]
      simpa only [chosen,hb,ite_true] using hc

noncomputable def overrideBit (v : α → Bool) (t : α) (b : Bool) (i : α) : Bool := by
  classical
  exact if i = t then b else v i

omit [WellFoundedLT α] in
theorem override_before (v : α → Bool) (t : α) (b : Bool) {i : α} (h : i < t) :
    overrideBit v t b i = v i := by
  classical
  simp [overrideBit,h.ne]

omit [WellFoundedLT α] in
theorem override_at (v : α → Bool) (t : α) (b : Bool) : overrideBit v t b t = b := by
  classical
  simp [overrideBit]

omit [WellFoundedLT α] in
theorem override_side {D : CutSystem α} (v : α → Bool) (t : α) (b : Bool) :
    chosen D (overrideBit v t b) t =
      (if b = v t then chosen D v t else (chosen D v t)ᶜ) := by
  classical
  have hp : (fun i : Set.Iio t => overrideBit v t b i.val) = fun i : Set.Iio t => v i.val :=
    funext fun i => override_before v t b i.property
  unfold chosen
  rw [hp,override_at]
  cases b <;> cases v t <;> simp

/-- One actual next split from a positive held state. There are no
intermediate true splits on the chosen continuation. -/
structure SplitStep {D : CutSystem α} {E : Set (Set ℕ)} (st : SearchState D E) where
  split : α
  child : Bool → SearchState D E
  start_le : st.label.stop ≤ split
  prefix_rel : ∀ b, Label.Prefix st.label (child b).label
  split_in_child : ∀ b, split < (child b).label.stop
  ends : ∀ b t, t < (child b).label.stop → t ≤ split
  bit : ∀ b, (child b).label.bit split = b
  held_sub : ∀ b, (child b).held ⊆ st.held
  literal : ∀ b, (child b).held ⊆ chosen D (child b).label.bit split
  nofork_small : ∀ b t, st.label.stop ≤ t → t < split →
    InIdeal E (st.held \ chosen D (child b).label.bit t)
  held_eq : ∀ b, (child b).held = st.held ∩ chosen D (child b).label.bit split

theorem next_split_exists {D : CutSystem α} {E : Set (Set ℕ)}
    (det : FullDetector D E) (succ : NextPosition α) (st : SearchState D E) :
    Nonempty (SplitStep st) := by
  classical
  let w := continueBits st
  let S : Set α := {t | ¬ InIdeal E (st.held \ chosen D w t)}
  have hS : S.Nonempty := det st.held st.positive w
  let t := wellFounded_lt.min S hS
  have ht : t ∈ S := wellFounded_lt.min_mem S hS
  have before (i : α) (hi : i < t) : InIdeal E (st.held \ chosen D w i) := by
    by_contra hn
    exact wellFounded_lt.not_lt_min S (show i ∈ S from hn) hi
  have hstart : st.label.stop ≤ t := by
    by_contra! h
    have he := chosen_agree D (fun i hi => continue_old st (hi.trans h)) (continue_old st h)
    exact ht (he.symm ▸ st.old_small t h)
  let Y (b : Bool) := st.held ∩ chosen D (overrideBit w t b) t
  have hpos (b : Bool) : ¬ InIdeal E (Y b) := by
    unfold Y
    rw [override_side]
    by_cases hb : b = w t
    · rw [ite_eq_left hb]
      exact continue_positive st t
    · rw [ite_eq_right hb]
      intro hn
      exact ht (hn.mono (fun _ hx => ⟨hx.1,hx.2⟩))
  let child (b : Bool) : SearchState D E :=
    { label := ⟨succ.next t, overrideBit w t b⟩
      held := Y b
      positive := hpos b
      old_small := by
        intro i hi
        rcases lt_or_eq_of_le (succ.before_next t i hi) with hlt | rfl
        · have he := chosen_agree D
            (fun j hj => override_before w t b (hj.trans hlt))
            (override_before w t b hlt)
          rw [he]
          exact (before i hlt).mono (sdiff_subset_sdiff_left inter_subset_left)
        · apply inIdeal_of_finite E
          exact finite_empty.subset (fun _ hx => (hx.2 hx.1.2).elim) }
  refine ⟨⟨t,child,hstart,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro b
    refine ⟨hstart.trans (succ.lt_next t).le,fun i hi => ?_⟩
    exact (continue_old st hi).symm.trans (override_before w t b (hi.trans_le hstart)).symm
  · intro b
    exact succ.lt_next t
  · intro b i hi
    exact succ.before_next t i hi
  · intro b
    exact override_at w t b
  · intro b
    exact inter_subset_left
  · intro b
    exact inter_subset_right
  · intro b i _ hi
    change InIdeal E (st.held \ chosen D (overrideBit w t b) i)
    rw [chosen_agree D (fun j hj => override_before w t b (hj.trans hi))
      (override_before w t b hi)]
    exact before i hi
  · intro b
    rfl

noncomputable def nextSplit {D : CutSystem α} {E : Set (Set ℕ)}
    (det : FullDetector D E) (succ : NextPosition α) (st : SearchState D E) : SplitStep st :=
  Classical.choice (next_split_exists det succ st)

noncomputable def searchTree {D : CutSystem α} {E : Set (Set ℕ)}
    (det : FullDetector D E) (succ : NextPosition α) (start : SearchState D E) :
    List Bool → SearchState D E
  | [] => start
  | b :: s => (nextSplit det succ (searchTree det succ start s)).child b

/-- The actual finite tree produced by the fixed cuts and detector,
with private terminal histories as in the original completed system. -/
noncomputable def buildActualForkTree {D : CutSystem α} {E : Set (Set ℕ)}
    (det : FullDetector D E) (succ : NextPosition α) (start : SearchState D E)
    (root : ∀ t, start.label.stop ≤ t) (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop, AlmostSubset a.val (chosen D (terminal a).bit t)) :
    ActualForkTree α E where
  cut := D
  held := fun s => (searchTree det succ start s).held
  history := fun s => (searchTree det succ start s).label
  terminal := terminal
  root_stop_le := root
  positive := fun s => (searchTree det succ start s).positive
  child_subset := fun b s => (nextSplit det succ (searchTree det succ start s)).held_sub b
  child_prefix := fun b s => (nextSplit det succ (searchTree det succ start s)).prefix_rel b
  splitAt := fun s => (nextSplit det succ (searchTree det succ start s)).split
  start_le_split := fun s => (nextSplit det succ (searchTree det succ start s)).start_le
  split_in_child := fun b s => (nextSplit det succ (searchTree det succ start s)).split_in_child b
  child_ends := fun b s => (nextSplit det succ (searchTree det succ start s)).ends b
  child_bit := fun b s => (nextSplit det succ (searchTree det succ start s)).bit b
  literal_split := fun b s => (nextSplit det succ (searchTree det succ start s)).literal b
  nofork_small := fun b s => (nextSplit det succ (searchTree det succ start s)).nofork_small b
  terminal_private := priv
  terminal_follows := follows

/-- Any no-max well order has the required immediate successor. -/
noncomputable def nextPosition [NoMaxOrder α] : NextPosition α where
  next := fun t => wellFounded_lt.min {i | t < i} (exists_gt t)
  lt_next := fun t => wellFounded_lt.min_mem {i | t < i} (exists_gt t)
  before_next := by
    intro t i hi
    by_contra! h
    exact wellFounded_lt.not_lt_min {j | t < j} h hi

/-- The root with empty strict history on any prescribed positive raw. -/
def rootState {D : CutSystem α} {E : Set (Set ℕ)} (zero : α)
    (hzero : ∀ t, zero ≤ t) (Y : Set ℕ) (hp : ¬ InIdeal E Y) : SearchState D E where
  label := ⟨zero,fun _ => false⟩
  held := Y
  positive := hp
  old_small := fun t ht => ((not_lt_of_ge (hzero t)) ht).elim

end Formalizations.MeetingMADBoundary
