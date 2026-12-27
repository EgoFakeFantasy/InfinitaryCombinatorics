import Formalizations.MeetingMADNegative.ActualFront
import Formalizations.MeetingMADNegative.BudgetFusion

/-!
# Actual countable level fusion of budgeted rich tree conditions

A level schedule supplies actual stronger trees preserving earlier
successors, and the exact cost receipts of the chosen dense fronts.
The literal intersection tree is constructed and its minimal budget at
every node is inherited at its stabilized level. No fusion condition
or branchwise summability is postulated as a conclusion.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal BigOperators

theorem BudgetTree.Stronger.refl {U E k w} (T : BudgetTree U E k w) :
    T.Stronger T := ⟨Reach.root,fun _ _ => Set.Subset.rfl⟩

/-- Later stronger trees are stronger than each earlier tree. -/
theorem stronger_chain {U E k w} (T : ℕ → BudgetTree U E k w)
    (step : ∀ j, (T (j+1)).Stronger (T j)) {i j : ℕ} (h : i ≤ j) :
    (T j).Stronger (T i) := by
  induction h with
  | refl => exact BudgetTree.Stronger.refl (T i)
  | @step j hj ih => exact (step j).trans ih

/-- The genuinely chosen stage conditions and their *actual*
post-front cost receipts. -/
structure BudgetFusionSchedule {U E k w} (root : Node) where
  trees : ℕ → BudgetTree U E k w
  stem_eq : ∀ j, (trees j).stem = root
  stronger : ∀ j, (trees (j+1)).Stronger (trees j)
  earlier : ∀ j t, Reach (trees (j+1)).succ root t →
    t.length < root.length+j → (trees (j+1)).succ t = (trees j).succ t
  budget : ℕ → ℝ≥0∞
  budgetFinite : (∑' j, budget j) < ∞
  receipt : ∀ j b, IsPacketBranch (trees (j+1)).succ root b →
    ∃ front : ℕ,
      (∀ n < front, (trees (j+1)).cost (root++branchPrefix b n) =
        (trees j).cost (root++branchPrefix b n)) ∧
      (∑' n, if front ≤ n then (trees (j+1)).cost (root++branchPrefix b n) else 0)
        ≤ budget j

noncomputable def BudgetFusionSchedule.finalSucc {U E k w root}
    (F : @BudgetFusionSchedule U E k w root) (t : Node) : Set Packet :=
  (F.trees (t.length-root.length+1)).succ t

noncomputable def BudgetFusionSchedule.finalMin {U E k w root}
    (F : @BudgetFusionSchedule U E k w root) (t : Node) : ℕ :=
  (F.trees (t.length-root.length+1)).minBudget t

/-- Actual successor membership in the stable row agrees with the
intersection across all stages at any node reachable throughout. -/
theorem BudgetFusionSchedule.final_subset {U E k w root}
    (F : @BudgetFusionSchedule U E k w root) {t : Node}
    (ht : ∀ j, Reach (F.trees j).succ root t) (j : ℕ) :
    F.finalSucc t ⊆ (F.trees j).succ t := by
  let m := t.length-root.length+1
  have hrootlen : root.length ≤ t.length := by
    obtain ⟨p,hp,_⟩ := (ht 0).path
    rw [hp,List.length_append]
    omega
  by_cases hj : j ≤ m
  · have hstrong := stronger_chain F.trees F.stronger hj
    have hr : Reach (F.trees m).succ (F.trees m).stem t := (F.stem_eq m).symm ▸ ht m
    exact hstrong.2 t hr
  · have hsame : ∀ i, m ≤ i → (F.trees i).succ t = (F.trees m).succ t := by
      intro i hi
      induction hi with
      | refl => rfl
      | @step i hi ih =>
          have hh : t.length < root.length+i := by dsimp [m] at hi; omega
          exact (F.earlier i t (ht (i+1)) hh).trans ih
    rw [hsame j (by omega)]
    exact Set.Subset.rfl

theorem BudgetFusionSchedule.final_reach {U E k w root}
    (F : @BudgetFusionSchedule U E k w root) {t : Node}
    (ht : Reach F.finalSucc root t) : ∀ j, Reach (F.trees j).succ root t := by
  induction ht with
  | root => exact fun _ => Reach.root
  | next ht hQ ih =>
      intro j
      exact Reach.next (ih j) (F.final_subset ih j hQ)

/-- The stabilized actual intersection is a genuine budgeted condition,
stronger than every stage. -/
noncomputable def BudgetFusionSchedule.fusion {U E k w root}
    (F : @BudgetFusionSchedule U E k w root) : BudgetTree U E k w where
  stem := root
  succ := F.finalSucc
  minBudget := F.finalMin
  arity t ht Q hQ := by
    let j := t.length-root.length+1
    have hreach : Reach (F.trees j).succ (F.trees j).stem t :=
      (F.stem_eq j).symm ▸ F.final_reach ht j
    exact (F.trees j).arity t hreach Q hQ
  localRich t ht := by
    let j := t.length-root.length+1
    have hreach : Reach (F.trees j).succ (F.trees j).stem t :=
      (F.stem_eq j).symm ▸ F.final_reach ht j
    exact (F.trees j).localRich t hreach
  branchFinite b hb := by
    have hb' : ∀ j, IsPacketBranch (F.trees j).succ root b := by
      intro j n
      exact (hb n).restrict Reach.root (fun t ht => F.final_subset (F.final_reach ht) j)
    let c (j n : ℕ) := (F.trees j).cost (root++branchPrefix b n)
    let final (n : ℕ) := (F.finalMin (root++branchPrefix b n) : ℝ≥0∞)*
      w (root++branchPrefix b n)
    have hstable : ∀ n, ∃ j, c j n = final n := by
      intro n
      refine ⟨n+1,?_⟩
      simp [c,final,BudgetTree.cost,finalMin,List.length_append]
    have hreceipt : ∀ j, ∃ front : ℕ,
        (∀ n < front, c (j+1) n = c j n) ∧
        (∑' n, if front ≤ n then c (j+1) n else 0) ≤ F.budget j :=
      fun j => F.receipt j b (hb' (j+1))
    choose front unchanged tail_budget using hreceipt
    have hfin := (F.trees 0).branchFinite b ((F.stem_eq 0).symm ▸ hb' 0)
    have hfin' : (∑' n, c 0 n) < ∞ := by
      change branchCost (F.trees 0).cost (F.trees 0).stem b < ∞ at hfin
      rw [F.stem_eq 0] at hfin
      exact hfin
    exact fusion_finite_budget c final F.budget front hstable unchanged tail_budget
      hfin' F.budgetFinite

theorem BudgetFusionSchedule.fusion_stronger {U E k w root}
    (F : @BudgetFusionSchedule U E k w root) (j : ℕ) :
    F.fusion.Stronger (F.trees j) := by
  refine ⟨?_,?_⟩
  · change Reach (F.trees j).succ (F.trees j).stem root
    rw [F.stem_eq j]
    exact Reach.root
  · intro t ht
    exact F.final_subset (F.final_reach ht) j

#print axioms BudgetFusionSchedule.final_reach
#print axioms BudgetFusionSchedule.fusion
#print axioms BudgetFusionSchedule.fusion_stronger

end Formalizations.MeetingMADNegative

