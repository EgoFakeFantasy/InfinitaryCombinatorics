import Formalizations.MeetingMADNegative.ActualFusion

namespace Formalizations.MeetingMADNegative
open scoped ENNReal BigOperators

theorem branchPrefix_split (b : ℕ → Packet) (n m : ℕ) :
    branchPrefix b (n+m) = branchPrefix b n ++ branchPrefix (fun i => b (n+i)) m := by
  unfold branchPrefix
  rw [List.ofFn_add]
  rfl

theorem IsPacketBranch.tail_after {S : Node → Set Packet} {root : Node}
    {b : ℕ → Packet} (h : IsPacketBranch S root b) (n : ℕ) :
    IsPacketBranch S (root++branchPrefix b n) (fun i => b (n+i)) := by
  intro m
  have hp := h (n+m)
  rw [branchPrefix_split] at hp
  exact (validPath_append _ _).mp hp |>.2

/-- The zero-padded tail has no greater sum than its shifted sequence. -/
theorem padded_tail_tsum_le (g : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' n, if m ≤ n then g n else 0) ≤ ∑' n, g (m+n) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  by_cases hN : N ≤ m
  · have he : (∑ n ∈ Finset.range N, if m ≤ n then g n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have ht := Finset.mem_range.mp hn
      simp [show ¬m ≤ n by omega]
    rw [he]
    exact bot_le
  · have hEq : N = m+(N-m) := by omega
    conv_lhs => rw [hEq,Finset.sum_range_add]
    have hzero : (∑ n ∈ Finset.range m, if m ≤ n then g n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp [show ¬m ≤ n by exact Nat.not_le_of_gt (Finset.mem_range.mp hn)]
    rw [hzero,zero_add]
    have he : ∀ n : ℕ, (if m ≤ m+n then g (m+n) else 0) = g (m+n) := by simp
    simp_rw [he]
    exact sum_le_tsum (Finset.range (N-m))

/-- A genuine pure level refinement preserves all earlier successor
sets, then reaches one actual dense uniform-budget leaf per branch. -/
structure LevelReceipt {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (D : BudgetTree U E k w → Prop)
    (ε : ℝ≥0∞) (level : ℕ) where
  tree : BudgetTree U E k w
  stem_eq : tree.stem = T.stem
  stronger : tree.Stronger T
  early : ∀ t, Reach tree.succ tree.stem t →
    t.length < tree.stem.length+level →
    tree.succ t = T.succ t ∧ tree.minBudget t = T.minBudget t
  leaf : ∀ b, IsPacketBranch tree.succ tree.stem b →
    ∃ n : ℕ, level ≤ n ∧ ∃ Q : BudgetTree U E k w,
      Q.stem = tree.stem++branchPrefix b n ∧ Q.Stronger T ∧ D Q ∧ Q.UniformBudget ε ∧
      (∀ i < n, tree.minBudget (tree.stem++branchPrefix b i) =
        T.minBudget (tree.stem++branchPrefix b i)) ∧
      ∀ u, Q.stem <+: u →
        tree.succ u = Q.succ u ∧ tree.minBudget u = Q.minBudget u

/-- Refine simultaneously at every actual node on one level, retaining
all literal earlier successors and all earlier minimum costs. -/
theorem BudgetTree.level_dense_refinement {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (hu : (U : Filter ℕ) ≤ Filter.atTop) (hs : PairRamsey U)
    (D : BudgetTree U E k w → Prop)
    (dense : ∀ P, ∃ Q, Q.Stronger P ∧ D Q)
    (downward : ∀ P Q, Q.Stronger P → D P → D Q)
    (wf : ∀ t, w t < ∞) {ε : ℝ≥0∞} (he : 0 < ε)
    (level : ℕ) (T : BudgetTree U E k w) :
    Nonempty (LevelReceipt T D ε level) := by
  classical
  induction level generalizing T with
  | zero =>
      obtain ⟨G⟩ := T.budgeted_dense_front hu hs D dense downward wf he
      refine ⟨⟨G.tree,G.stem_eq,G.stronger,?_,?_⟩⟩
      · intro t ht hlen
        obtain ⟨p,hp,_⟩ := ht.path
        rw [hp,List.length_append] at hlen
        omega
      · intro b hb
        obtain ⟨n,Q,hQ,hstrong,hD,hunif,hbefore,hdesc⟩ := G.leaf b hb
        exact ⟨n,Nat.zero_le _,Q,hQ,hstrong,hD,hunif,hbefore,hdesc⟩
  | succ level ih =>
      let t := T.stem
      let R := T.succ t
      have hr := T.localRich t Reach.root
      let P (Q : R) := T.restrictStem (child t Q.val) (Reach.next Reach.root Q.property)
      have hG : ∀ Q : R, Nonempty (LevelReceipt (P Q) D ε level) :=
        fun Q => ih (P Q)
      let G : ∀ Q : R, LevelReceipt (P Q) D ε level := fun Q => Classical.choice (hG Q)
      let C : ∀ Q : R, BudgetTree U E k w := fun Q => (G Q).tree
      have hst : ∀ Q : R, (C Q).stem = child t Q.val := fun Q => (G Q).stem_eq
      let C0 := BudgetTree.graft t (T.minBudget t) R hr (fun Q hQ => T.arity t Reach.root Q hQ)
        (wf t) C hst
      have hC0 : C0.Stronger T :=
        BudgetTree.graft_stronger T t Reach.root (T.minBudget t) R hr
          (fun Q hQ => T.arity t Reach.root Q hQ) (wf t) Set.Subset.rfl C hst
          (fun Q => (G Q).stronger.trans (T.restrictStem_stronger _ _))
      refine ⟨⟨C0,rfl,hC0,?_,?_⟩⟩
      · intro u hu hlen
        change Reach (graftSucc t C) t u at hu
        rcases graft_reach_cases C hst hu with rfl | ⟨Q,hQ⟩
        · exact ⟨graftSucc_self t C,graftMin_self t _ C⟩
        · have hp : child t Q.val <+: u := by
            obtain ⟨p,hp,_⟩ := hQ.path
            rw [hp,hst Q]
            exact List.prefix_append _ _
          have hlen' : u.length < (C Q).stem.length+level := by
            rw [hst Q]
            simp only [child,List.length_append,List.length_cons,List.length_nil]
            change u.length < t.length+1+level
            change u.length < t.length+(level+1) at hlen
            omega
          have he := (G Q).early u hQ hlen'
          change graftSucc t C u = T.succ u ∧ graftMin t (T.minBudget t) C u = T.minBudget u
          rw [graftSucc_child C Q hp,graftMin_child _ C Q hp]
          exact he
      · intro b hb
        obtain ⟨hq,hb'⟩ := graft_branch_tail C hst hb
        let Q : R := ⟨b 0,hq⟩
        let b' := fun i => b (i+1)
        obtain ⟨n,hn,F,hF,hstrong,hD,hunif,hbefore,hdesc⟩ := (G Q).leaf b' hb'
        have heq : ∀ i, C0.stem++branchPrefix b (i+1) =
            (C Q).stem++branchPrefix b' i := by
          intro i
          rw [branchPrefix_head,hst Q]
          simp [C0,BudgetTree.graft,child,Q,b',List.append_assoc]
        refine ⟨n+1,by omega,F,hF.trans (heq n).symm,
          hstrong.trans (T.restrictStem_stronger _ _),hD,hunif,?_,?_⟩
        · intro i hi
          cases i with
          | zero =>
              change graftMin t (T.minBudget t) C (t++[]) = T.minBudget (t++[])
              simpa using graftMin_self t (T.minBudget t) C
          | succ i =>
              have hp : child t Q.val <+: C0.stem++branchPrefix b (i+1) := by
                rw [heq i,hst Q]
                exact List.prefix_append _ _
              change graftMin t (T.minBudget t) C (C0.stem++branchPrefix b (i+1)) =
                T.minBudget (C0.stem++branchPrefix b (i+1))
              rw [graftMin_child _ C Q hp,heq i]
              exact hbefore i (by omega)
        · intro u hu
          have hp : child t Q.val <+: F.stem := by
            rw [hF,hst Q]
            exact List.prefix_append _ _
          have hp' := hp.trans hu
          change graftSucc t C u = F.succ u ∧ graftMin t (T.minBudget t) C u = F.minBudget u
          rw [graftSucc_child C Q hp',graftMin_child _ C Q hp']
          exact hdesc u hu

/-- The actual leaf's uniform branch budget gives the exact post-front
stage budget receipt used in countable level fusion. -/
theorem LevelReceipt.cost_receipt {U E k w} {T : BudgetTree U E k w}
    {D : BudgetTree U E k w → Prop} {ε : ℝ≥0∞} {level : ℕ}
    (G : LevelReceipt T D ε level)
    (b : ℕ → Packet) (hb : IsPacketBranch G.tree.succ G.tree.stem b) :
    ∃ front : ℕ,
      (∀ n < front, G.tree.cost (G.tree.stem++branchPrefix b n) =
        T.cost (G.tree.stem++branchPrefix b n)) ∧
      (∑' n, if front ≤ n then G.tree.cost (G.tree.stem++branchPrefix b n) else 0) ≤ ε := by
  obtain ⟨n,_,Q,hQ,hstrong,hD,hunif,hbefore,hdesc⟩ := G.leaf b hb
  let b' := fun j => b (n+j)
  have htail : IsPacketBranch Q.succ Q.stem b' := by
    have h := hb.tail_after n
    intro m
    have hs := (ValidPath.congr_desc (fun u hu => (hdesc u (hQ.symm ▸ hu)).1) _).mp (h m)
    exact hQ.symm ▸ hs
  have heq : ∀ j, G.tree.cost (G.tree.stem++branchPrefix b (n+j)) =
      Q.cost (Q.stem++branchPrefix b' j) := by
    intro j
    rw [branchPrefix_split,← List.append_assoc,← hQ]
    exact congrArg (fun r : ℕ => (r : ℝ≥0∞)*w _) (hdesc _ (List.prefix_append _ _)).2
  refine ⟨n,fun i hi => congrArg (fun r : ℕ => (r : ℝ≥0∞)*w _) (hbefore i hi),?_⟩
  calc
    (∑' i, if n ≤ i then G.tree.cost (G.tree.stem++branchPrefix b i) else 0)
        ≤ ∑' j, G.tree.cost (G.tree.stem++branchPrefix b (n+j)) :=
          padded_tail_tsum_le _ n
    _ = branchCost Q.cost Q.stem b' := by unfold branchCost; simp_rw [heq]
    _ ≤ ε := hunif b' htail

#print axioms BudgetTree.level_dense_refinement
#print axioms LevelReceipt.cost_receipt

end Formalizations.MeetingMADNegative
