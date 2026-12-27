import Formalizations.MeetingMADNegative.BooleanOldBudget

namespace Formalizations.MeetingMADNegative
open scoped ENNReal BigOperators

theorem ValidPath.nth_successor {S : Node → Set Packet} {root : Node}
    {p : List Packet} (h : ValidPath S root p)
    (i : ℕ) (hi : i<p.length) :
    p[i] ∈ S (root++p.take i) := by
  induction p generalizing root i with
  | nil => simp at hi
  | cons Q q ih =>
      cases i with
      | zero => simpa using h.1
      | succ i =>
          have hi' : i<q.length := by simpa using hi
          simpa [child,List.take_succ_cons,List.append_assoc] using ih h.2 i hi'

/-- Every literal digit beyond the old stem comes from one actual
reachable successor row of the original tree. -/
theorem BudgetTree.stem_step_after {U E k w}
    {T P : BudgetTree U E k w} (hP : P.Stronger T)
    (n : ℕ) (hlo : T.stem.length≤n) (hhi : n<P.stem.length) :
    Reach T.succ T.stem (P.stem.take n) ∧
      stemDigit P n hhi ∈ T.succ (P.stem.take n) := by
  obtain ⟨p,hp,hvalid⟩ := hP.1.path
  let i := n-T.stem.length
  have he : T.stem.length+i=n := by dsimp [i]; omega
  have hi : i<p.length := by
    rw [hp,List.length_append] at hhi
    dsimp [i]
    omega
  have htake : P.stem.take n=T.stem++p.take i := by
    rw [hp,← he,List.take_append]
    simp [i]
  have hdigit : stemDigit P n hhi=p[i] := by
    unfold stemDigit
    have hhi' : n<(T.stem++p).length := hp ▸ hhi
    have hd : (T.stem++p)[n] = p[i] := List.getElem_append_right hlo
    have heq := congrArg (fun l : Node => l[n]?) hp
    exact Option.some.inj ((List.getElem?_eq_getElem hhi).symm.trans
      (heq.trans ((List.getElem?_eq_getElem hhi').trans (congrArg some hd))))
  rw [htake,hdigit]
  exact ⟨Reach.extend_path Reach.root (hvalid.mono_prefix (List.take_prefix _ _)),
    hvalid.nth_successor i hi⟩

theorem pathCost_eq_range_take (c : Node → ℝ≥0∞) (t : Node) (p : List Packet) :
    pathCost c t p = ∑ i ∈ Finset.range p.length, c (t++p.take i) := by
  induction p generalizing t with
  | nil => rfl
  | cons Q q ih =>
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [pathCost,ih,List.take_zero,List.append_nil]
      rw [add_comm (c t)]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [child,List.take_succ_cons,List.append_assoc]

/-- The exact current stem is a finite valid path in a stronger
condition. Zero-padded costs of its rows after the old stem add up
to the actual path cost. -/
theorem BudgetTree.stem_charges {U E k w} {T P : BudgetTree U E k w}
    (hP : P.Stronger T) :
    ∃ p : List Packet, P.stem=T.stem++p ∧ ValidPath T.succ T.stem p ∧
      (∑ n ∈ Finset.range P.stem.length,
        if T.stem.length≤n then T.cost (P.stem.take n) else 0) =
      pathCost T.cost T.stem p := by
  obtain ⟨p,hp,hvalid⟩ := hP.1.path
  refine ⟨p,hp,hvalid,?_⟩
  rw [hp,List.length_append,Finset.sum_range_add]
  have hz : (∑ n ∈ Finset.range T.stem.length,
      if T.stem.length≤n then T.cost ((T.stem++p).take n) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [show ¬T.stem.length≤n from Nat.not_le_of_gt (Finset.mem_range.mp hn)]
  rw [hz,zero_add,pathCost_eq_range_take]
  apply Finset.sum_congr rfl
  intro i hi
  have hge : T.stem.length ≤ T.stem.length+i := Nat.le_add_right _ _
  simp [List.take_append,List.take_of_length_le hge,hge]

/-- A uniform-budget stronger stem bounds *every* initial partial
sum of zero-padded future charges. -/
theorem BudgetTree.UniformBudget.stem_partial_charges {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ Filter.atTop) {E k w}
    {T P : BudgetTree U E k w} (hP : P.Stronger T)
    {ε : ℝ≥0∞} (hb : T.UniformBudget ε) (N : ℕ) (hN : N≤P.stem.length) :
    (∑ n ∈ Finset.range N,
      if T.stem.length≤n then T.cost (P.stem.take n) else 0) ≤ ε := by
  obtain ⟨p,_,hp,hcost⟩ := T.stem_charges hP
  calc
    _ ≤ ∑ n ∈ Finset.range P.stem.length,
          if T.stem.length≤n then T.cost (P.stem.take n) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun _ _ _ => bot_le)
    _ = pathCost T.cost T.stem p := hcost
    _ ≤ ε := hb.finite_path hu hp

#print axioms BudgetTree.stem_step_after
#print axioms BudgetTree.UniformBudget.stem_partial_charges

end Formalizations.MeetingMADNegative

