import Formalizations.MeetingMADNegative.BudgetCondition

namespace Formalizations.MeetingMADNegative
open Filter
open scoped ENNReal BigOperators

/-- All fixed-arity packets form a zero-anchor rich set. -/
theorem full_zero_rich (U : Ultrafilter ℕ) (E : Set (Set ℕ))
    (k : ℕ) (hk : 0 < k) :
    MinRichAt U E k 0 {Q : Packet | Q.card = k} := by
  let L : RichLift Set.univ (⋃₀ (∅ : Set (Set ℕ))) k 0 :=
    { disjoint := by simp
      proper := hk
      packet p := p.points.toFinset
      card_eq p := by simpa using p.card
      base_subset _ := Finset.Subset.refl _
      extras_mem p x hx hnot := False.elim (hnot (List.mem_toFinset.mp hx)) }
  exact ⟨⟨Set.univ,∅,Filter.univ_mem,Set.finite_empty,Set.empty_subset _,L,L.card_eq⟩,
    fun j hj => False.elim (Nat.not_lt_zero j hj)⟩

/-- The actual full zero-cost condition exists for every sequence of
positive fixed source arities. -/
noncomputable def BudgetTree.full (U : Ultrafilter ℕ) (E : Set (Set ℕ))
    (k : Node → ℕ) (w : Node → ℝ≥0∞) (hk : ∀ t, 0 < k t) :
    BudgetTree U E k w where
  stem := []
  succ t := {Q | Q.card = k t}
  minBudget _ := 0
  arity _ _ _ hQ := hQ
  localRich t _ := full_zero_rich U E (k t) (hk t)
  branchFinite b _ := by simp [branchCost]

/-- The rich successor condition really gives a nonempty successor
set at each reachable node. -/
theorem BudgetTree.successor_nonempty {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) {t : Node} (ht : Reach T.succ T.stem t) :
    (T.succ t).Nonempty := by
  obtain ⟨Q,hQ,_,_,_⟩ := rich_packet_large U hu (T.localRich t ht).1 0
  exact ⟨Q,hQ⟩

/-- Every actual condition has a real branch, constructed from its
literal rich successor sets. -/
theorem BudgetTree.exists_branch {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) :
    ∃ b, IsPacketBranch T.succ T.stem b := by
  classical
  let I := {p : List Packet // ValidPath T.succ T.stem p}
  have hsucc (p : I) : ∃ Q : Packet, Q ∈ T.succ (T.stem++p.val) :=
    T.successor_nonempty hu (Reach.extend_path Reach.root p.property)
  choose Q hQ using hsucc
  let q : I → List Packet := fun p => [Q p]
  have hq (p : I) : ValidPath T.succ (T.stem++p.val) (q p) := ⟨hQ p,trivial⟩
  let P := iteratePaths q hq
  have hstep (n : ℕ) : (P n).val <+: (P (n+1)).val := List.prefix_append _ _
  have hlen (n : ℕ) : (P n).val.length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change ((P n).val ++ q (P n)).length = n+1
        rw [List.length_append,ih]
        rfl
  obtain ⟨b,hb⟩ := nested_packet_branch (fun n => (P n).val) (fun n => (hlen n).ge) hstep
  refine ⟨b,?_⟩
  intro n
  have h := hb n
  rw [hlen n] at h
  rw [h]
  exact (P n).property

/-- Every actual packet of a branch obeys the prescribed source arity. -/
theorem BudgetTree.branch_packet_card {U E k w}
    (T : BudgetTree U E k w) {b : ℕ → Packet}
    (hb : IsPacketBranch T.succ T.stem b) (n : ℕ) :
    (b n).card = k (T.stem++branchPrefix b n) := by
  have hv := hb (n+1)
  rw [branchPrefix_succ] at hv
  have hp := (validPath_append _ _).mp hv
  exact T.arity _ (Reach.extend_path Reach.root hp.1) _ hp.2.1

#print axioms BudgetTree.full
#print axioms BudgetTree.exists_branch
#print axioms BudgetTree.branch_packet_card

end Formalizations.MeetingMADNegative
