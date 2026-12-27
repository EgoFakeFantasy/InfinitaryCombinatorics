import Formalizations.MeetingMADBoundary.FinBWPlus

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.SetIdeal InfinitaryCombinatorics.Forcing

/-- With no old actors the ordinary generated ideal is exactly Fin. -/
theorem empty_family_ideal_finite {Y : Set ℕ} (h : InIdeal (∅ : Set (Set ℕ)) Y) :
    Y.Finite := by
  obtain ⟨F,_,hF,h⟩ := h
  have he : F = ∅ := Set.subset_empty_iff.mp hF
  simpa [he,AlmostSubset] using h

variable {α : Type*} [LinearOrder α]

/-- Exactly the literal child-intersection rule of the original
ordinary search. -/
def LiteralChildren {E : Set (Set ℕ)} (T : ActualForkTree α E) : Prop :=
  ∀ b s, T.held (b :: s) =
    T.held s ∩ chosen T.cut (T.history (b :: s)).bit (T.splitAt s)

/-- The exact rule is not an additional premise of the canonical
ordinary construction: every chosen step retains its literal
intersection equality through the choice operation. -/
theorem build_literal_children [WellFoundedLT α]
    {D : CutSystem α} {E : Set (Set ℕ)} (det : FullDetector D E)
    (succ : NextPosition α) (start : SearchState D E)
    (root : ∀ t, start.label.stop ≤ t) (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t)) :
    LiteralChildren (buildActualForkTree det succ start root terminal priv follows) := by
  intro b s
  exact (nextSplit det succ (searchTree det succ start s)).held_eq b

theorem completed_literal_children [WellFoundedLT α] [NoMaxOrder α] [OrderBot α]
    {D : CutSystem α} {E : Set (Set ℕ)} (det : FullDetector D E)
    (Y : Set ℕ) (hp : ¬ InIdeal E Y) (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t)) :
    LiteralChildren (completedTree det Y hp terminal priv follows) :=
  build_literal_children det nextPosition (rootState ⊥ (fun _ => bot_le) Y hp)
    (fun _ => bot_le) terminal priv follows

theorem actual_nofork_pulled_small
    (T : ActualForkTree α (∅ : Set (Set ℕ))) (J : SetIdeal ℕ) (hJ : Admissible J)
    {f : ℕ → ℕ} (inj : Function.Injective f) {Q A : Set ℕ}
    (s : List Bool) (b : Bool) (t : α)
    (ht0 : (T.history s).stop ≤ t) (ht1 : t < T.splitAt s)
    (hA : IdealEq J A (Q ∩ f ⁻¹' T.held s)) :
    J.Small (· ∈ (A \ f ⁻¹' chosen T.cut (T.history (b :: s)).bit t)) :=
  ordinary_nofork_transfer J hJ inj hA
    (empty_family_ideal_finite (T.nofork_small b s t ht0 ht1))

theorem actual_fork_both_pulled_update
    {E : Set (Set ℕ)} (T : ActualForkTree α E) (he : LiteralChildren T)
    (J : SetIdeal ℕ) {f : ℕ → ℕ} {Q A : Set ℕ} (s : List Bool) (b : Bool)
    (hA : IdealEq J A (Q ∩ f ⁻¹' T.held s)) :
    IdealEq J (A ∩ f ⁻¹' chosen T.cut (T.history (b :: s)).bit (T.splitAt s))
      (Q ∩ f ⁻¹' T.held (b :: s)) := by
  rw [he b s]
  exact fork_both_update J hA

theorem actual_fork_unique_pulled_update
    {E : Set (Set ℕ)} (T : ActualForkTree α E) (he : LiteralChildren T)
    (J : SetIdeal ℕ) {f : ℕ → ℕ} {Q A : Set ℕ} (s : List Bool) (b : Bool)
    (hA : IdealEq J A (Q ∩ f ⁻¹' T.held s))
    (hs : J.Small (· ∈ (A \ f ⁻¹' chosen T.cut (T.history (b :: s)).bit (T.splitAt s)))) :
    IdealEq J A (Q ∩ f ⁻¹' T.held (b :: s)) := by
  rw [he b s]
  exact fork_unique_update J hA hs

/-- Any finite sequence of actual pulled-back J updates (both positive:
intersect, unique positive side: leave held fixed) has the exact
modulo-J invariant at each ordinary fork depth. Intermediary opposite
smallness is then the previous theorem. -/
theorem actual_pulled_path_invariant
    {E : Set (Set ℕ)} (T : ActualForkTree α E) (he : LiteralChildren T)
    (J : SetIdeal ℕ) {f : ℕ → ℕ} (Q : Set ℕ) (x : Sacks.Space)
    (A : ℕ → Set ℕ) (h0 : IdealEq J (A 0) (Q ∩ f ⁻¹' T.held []))
    (hstep : ∀ n, let s := PiNat.res x n
      let V := f ⁻¹' chosen T.cut (T.history (x n :: s)).bit (T.splitAt s)
      A (n+1) = A n ∩ V ∨ (A (n+1) = A n ∧ J.Small (· ∈ (A n \ V)))) :
    ∀ n, IdealEq J (A n) (Q ∩ f ⁻¹' T.held (PiNat.res x n)) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [PiNat.res_succ]
    obtain h | ⟨h,hs⟩ := hstep n
    · rw [h]
      exact actual_fork_both_pulled_update T he J _ _ ih
    · rw [h]
      exact actual_fork_unique_pulled_update T he J _ _ ih hs

/-- Following every actual selected ordinary fork side is enough to
follow all finite held cells, because only finite intersections enter
at each finite depth. -/
theorem actual_side_follower_cells
    {E : Set (Set ℕ)} (T : ActualForkTree α E) (he : LiteralChildren T)
    (S : Set ℕ) (x : Sacks.Space) (hroot : AlmostSubset S (T.held []))
    (hs : ∀ n, AlmostSubset S (chosen T.cut
      (T.history (x n :: PiNat.res x n)).bit (T.splitAt (PiNat.res x n)))) :
    ∀ n, AlmostSubset S (T.held (PiNat.res x n)) := by
  intro n
  induction n with
  | zero => exact hroot
  | succ n ih =>
    rw [PiNat.res_succ,he]
    exact (ih.union (hs n)).subset (fun z hz => by
      by_cases h : z ∈ T.held (PiNat.res x n)
      · exact Or.inr ⟨hz.1,fun h' => hz.2 ⟨h,h'⟩⟩
      · exact Or.inl ⟨hz.1,h⟩)

/-- The adversarial hFinBW obstruction can be phrased directly on
the actual selected fork sides, not on a guessed sequence of held raws. -/
theorem non_hfinbw_blocks_actual_side_followers [WellFoundedLT α]
    {E : Set (Set ℕ)} (T : ActualForkTree α E) (he : LiteralChildren T)
    (J : SetIdeal ℕ) (hJ : ¬ HereditaryCantorFinBW J) :
    ∃ Q : Set ℕ, Positive J Q ∧ ∃ f : ℕ → ℕ, Function.Injective f ∧
      (∀ n, f n ∈ T.held []) ∧
      ∀ R ⊆ Q, ∀ x : Sacks.Space, (∀ n, AlmostSubset (f '' R)
        (chosen T.cut (T.history (x n :: PiNat.res x n)).bit (T.splitAt (PiNat.res x n)))) →
        ¬ Positive J R := by
  obtain ⟨Q,hQ,c,f,hi,hf,hn⟩ := non_hfinbw_blocks_actual_followers T J hJ
  have hroot (n : ℕ) : f n ∈ T.held [] :=
    T.binaryCells.branch_subset (c n) (Nat.zero_le n) (hf n)
  refine ⟨Q,hQ,f,hi,hroot,fun R hR x hs => hn R hR x ?_⟩
  apply actual_side_follower_cells T he _ x _ hs
  exact almostSubset_of_subset (fun z ⟨n,_,hnz⟩ => hnz ▸ hroot n)

/-- The same hFinBW obstruction is realized by the actual constructed
ordinary tree of the completed immutable system, with no added
literal-update axiom. -/
theorem non_hfinbw_blocks_completed_followers [WellFoundedLT α] [NoMaxOrder α] [OrderBot α]
    {D : CutSystem α} {E : Set (Set ℕ)} (det : FullDetector D E)
    (Y : Set ℕ) (hp : ¬ InIdeal E Y) (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop,
      AlmostSubset a.val (chosen D (terminal a).bit t))
    (J : SetIdeal ℕ) (hJ : ¬ HereditaryCantorFinBW J) :
    let T := completedTree det Y hp terminal priv follows
    ∃ Q : Set ℕ, Positive J Q ∧ ∃ f : ℕ → ℕ, Function.Injective f ∧
      (∀ n, f n ∈ T.held []) ∧
      ∀ R ⊆ Q, ∀ x : Sacks.Space, (∀ n, AlmostSubset (f '' R)
        (chosen T.cut (T.history (x n :: PiNat.res x n)).bit (T.splitAt (PiNat.res x n)))) →
        ¬ Positive J R :=
  non_hfinbw_blocks_actual_side_followers _ (completed_literal_children det Y hp terminal priv follows) J hJ

end Formalizations.MeetingMADBoundary
