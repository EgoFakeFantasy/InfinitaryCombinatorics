import Formalizations.MeetingMADNegative.BudgetCondition

namespace Formalizations.MeetingMADNegative
open Filter
open scoped ENNReal BigOperators

noncomputable def targetHits (Q : Finset ℕ) (a : Set ℕ) : Finset ℕ := by
  classical
  exact Q.filter (fun x => x ∈ a)
/-- Each old actor can be avoided by all literal free positions, with no
increase in the minimum anchor cost. The packets and all old anchor
positions are retained. -/
theorem BudgetTree.avoid_old_actor {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (a : Set ℕ) (ha : aᶜ ∈ U) :
    ∃ T' : BudgetTree U E k w,
      T'.stem = T.stem ∧ T'.Stronger T ∧
      (∀ t, T'.minBudget t = T.minBudget t) ∧
      ∀ t, Reach T'.succ T'.stem t → ∀ Q ∈ T'.succ t,
        (targetHits Q a).card ≤ T'.minBudget t := by
  classical
  let I := {t : Node // Reach T.succ T.stem t}
  have hlocal : ∀ i : I, ∃ (Y : Set ℕ) (F : Set (Set ℕ)), Y ∈ U ∧
      F.Finite ∧ F ⊆ E ∧ ∃ L : RichLift Y (⋃₀ F) (k i.val) (T.minBudget i.val),
        ∀ p, L.packet p ∈ T.succ i.val := fun i => (T.localRich i.val i.property).1
  choose Y F hY hf hFE L hL using hlocal
  let Z (i : I) := Y i ∩ aᶜ
  have hZ (i : I) : Z i ∈ U := inter_mem (hY i) ha
  let L' (i : I) := (L i).restrict (show Z i ⊆ Y i from Set.inter_subset_left)
  let S' : Node → Set Packet := fun t =>
    if ht : Reach T.succ T.stem t then Set.range (L' ⟨t,ht⟩).packet else ∅
  have hS' (i : I) : S' i.val = Set.range (L' i).packet := by
    unfold S'
    rw [dite_eq_left i.property]
  have hsub : ∀ t, S' t ⊆ T.succ t := by
    intro t Q hQ
    by_cases ht : Reach T.succ T.stem t
    · rw [show S' t = Set.range (L' ⟨t,ht⟩).packet from hS' ⟨t,ht⟩] at hQ
      obtain ⟨p,rfl⟩ := hQ
      exact hL ⟨t,ht⟩ (p.widen Set.inter_subset_left)
    · simp [S',ht] at hQ
  have hsame : ∀ t, Reach S' T.stem t → MinRichAt U E (k t) (T.minBudget t) (S' t) := by
    intro t ht
    let i : I := ⟨t,ht.mono hsub⟩
    refine ⟨?_,fun j hj hsmall =>
      (T.localRich t i.property).2 j hj (hsmall.mono (hsub t))⟩
    refine ⟨Z i,F i,hZ i,hf i,hFE i,L' i,?_⟩
    intro p
    rw [show S' t = Set.range (L' i).packet from hS' i]
    exact ⟨p,rfl⟩
  let T' := T.sameBudgetPrune S' hsub hsame
  refine ⟨T',rfl,T.sameBudgetPrune_stronger S' hsub hsame,fun _ => rfl,?_⟩
  intro t ht Q hQ
  let i : I := ⟨t,ht.mono hsub⟩
  change Q ∈ S' t at hQ
  rw [show S' t = Set.range (L' i).packet from hS' i] at hQ
  obtain ⟨p,rfl⟩ := hQ
  have hsmall : ((L' i).packet p).filter (fun x => x ∈ a) ⊆
      (L' i).packet p \ p.points.toFinset := by
    intro x hx
    obtain ⟨hxQ,hxa⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxQ,?_⟩
    intro hxp
    exact (p.mem x (List.mem_toFinset.mp hxp)).2 hxa
  exact (Finset.card_le_card hsmall).trans_eq ((L' i).extras_card p)

#print axioms BudgetTree.avoid_old_actor

end Formalizations.MeetingMADNegative

