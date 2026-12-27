import Formalizations.MeetingMADNegative.LevelRead

/-!
# Fusion of actual node-specific local reads

At level j all current subtrees really undergo their pure read
refinement. The resulting literal countable fusion retains every
one of the stored local results, not just a branchwise menu bound.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal BigOperators

theorem BudgetTree.all_node_reads {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (Result : BudgetTree U E k w → Prop)
    (pureMono : ∀ P Q, Q.Stronger P → Q.stem=P.stem → Result P → Result Q)
    (base : ∀ (ε : ℝ≥0∞), 0 < ε → ∀ P,
      ∃ G : GraftedFront P (fun _ => True) ε P.stem, Result G.tree)
    (wf : ∀ t, w t < ∞)
    (ε : ℕ → ℝ≥0∞) (he : ∀ j, 0 < ε j)
    (hε : (∑' j, ε j) < ∞)
    (T : BudgetTree U E k w) :
    ∃ S : BudgetTree U E k w,
      S.stem=T.stem ∧ S.Stronger T ∧
      ∀ t, ∀ ht : Reach S.succ S.stem t, Result (S.restrictStem t ht) := by
  classical
  have hnext : ∀ j P, ∃ G : LevelReceipt P (fun _ => True) (ε j) j,
      ∀ t, ∀ ht : Reach G.tree.succ G.tree.stem t,
        t.length=G.tree.stem.length+j → Result (G.tree.restrictStem t ht) :=
    fun j P => BudgetTree.level_pure_refinement Result pureMono (base (ε j) (he j)) wf j P
  choose G reads using hnext
  let trees : ℕ → BudgetTree U E k w :=
    Nat.rec T (fun j P => (G j P).tree)
  have hstep (j : ℕ) : trees (j+1) = (G j (trees j)).tree := rfl
  have hstem (j : ℕ) : (trees j).stem = T.stem := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [hstep, (G j (trees j)).stem_eq,ih]
  have hsG (j : ℕ) : (G j (trees j)).tree.stem = T.stem :=
    (G j (trees j)).stem_eq.trans (hstem j)
  have hstrong (j : ℕ) : (trees (j+1)).Stronger (trees j) := (G j (trees j)).stronger
  let F : BudgetFusionSchedule T.stem :=
    { trees := trees
      stem_eq := hstem
      stronger := hstrong
      earlier := by
        intro j t ht hlen
        have ht' : Reach (G j (trees j)).tree.succ (G j (trees j)).tree.stem t :=
          (hstem (j+1)).symm ▸ ht
        have hlen' : t.length < (G j (trees j)).tree.stem.length+j := by
          simpa only [hsG j] using hlen
        exact ((G j (trees j)).early t ht' hlen').1
      budget := ε
      budgetFinite := hε
      receipt := by
        intro j b hb
        have hb' : IsPacketBranch (G j (trees j)).tree.succ (G j (trees j)).tree.stem b :=
          (hstem (j+1)).symm ▸ hb
        have h := (G j (trees j)).cost_receipt b hb'
        rw [hsG j] at h
        exact h }
  let S := F.fusion
  refine ⟨S,rfl,F.fusion_stronger 0,?_⟩
  intro t ht
  let j := t.length-T.stem.length
  have hj : t.length=T.stem.length+j := by
    have hle := ht.prefix.length_le
    change T.stem.length ≤ t.length at hle
    dsimp [j]
    omega
  have ht' := F.final_reach ht (j+1)
  have htG : Reach (G j (trees j)).tree.succ (G j (trees j)).tree.stem t :=
    (hstem (j+1)).symm ▸ ht'
  have hj' : t.length=(G j (trees j)).tree.stem.length+j := by
    simpa only [hsG j] using hj
  have hR := reads j (trees j) t htG hj'
  have hmono : (S.restrictStem t ht).Stronger
      ((G j (trees j)).tree.restrictStem t htG) := by
    refine ⟨Reach.root,?_⟩
    intro u hu
    have huS : Reach S.succ S.stem u := ht.trans_same hu
    exact F.final_subset (F.final_reach huS) (j+1)
  exact pureMono _ _ hmono rfl hR

#print axioms BudgetTree.all_node_reads

end Formalizations.MeetingMADNegative

