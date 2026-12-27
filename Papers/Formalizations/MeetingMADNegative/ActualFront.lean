import Formalizations.MeetingMADNegative.BudgetGraft

namespace Formalizations.MeetingMADNegative
open Filter
open scoped ENNReal BigOperators

/-- A grafted front receipt gives a genuine stronger condition and, on
every actual branch, one concrete leaf subtree. The budgets before that
leaf stay exactly those of the original condition. The full descendant
tree at the leaf is the actual selected subtree, not a mere promise. -/
structure GraftedFront {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (D : BudgetTree U E k w → Prop)
    (ε : ℝ≥0∞) (t : Node) where
  tree : BudgetTree U E k w
  stem_eq : tree.stem = t
  stronger : tree.Stronger T
  leaf : ∀ b, IsPacketBranch tree.succ tree.stem b →
    ∃ n : ℕ, ∃ Q : BudgetTree U E k w,
      Q.stem = tree.stem++branchPrefix b n ∧
      Q.Stronger T ∧ D Q ∧ Q.UniformBudget ε ∧
      (∀ i < n, tree.minBudget (tree.stem++branchPrefix b i) =
        T.minBudget (tree.stem++branchPrefix b i)) ∧
      ∀ u, Q.stem <+: u →
        tree.succ u = Q.succ u ∧ tree.minBudget u = Q.minBudget u

/-- Graft the actual uniform-budget stop witnesses along the intrinsic
well-founded front, paying all branch costs. -/
theorem FrontWitness.graft_actual {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (D : BudgetTree U E k w → Prop)
    (ε : ℝ≥0∞) (wf : ∀ t, w t < ∞)
    {t : Node} (W : FrontWitness U E k T.minBudget T.succ (T.Stop D ε) t)
    (ht : Reach T.succ T.stem t) :
    Nonempty (GraftedFront T D ε t) := by
  classical
  induction W with
  | stop h =>
      obtain ⟨Q,hstem,hstrong,hD,hunif⟩ := h
      refine ⟨⟨Q,hstem,hstrong,?_⟩⟩
      intro b hb
      exact ⟨0,Q,by simp [branchPrefix],hstrong,hD,hunif,
        (fun i hi => False.elim (Nat.not_lt_zero _ hi)),fun _ _ => ⟨rfl,rfl⟩⟩
  | @split t R hR hr W ih =>
      have hchild : ∀ Q : R, Nonempty (GraftedFront T D ε (child t Q.val)) :=
        fun Q => ih Q (Reach.next ht (hR Q.property))
      let G : ∀ Q : R, GraftedFront T D ε (child t Q.val) :=
        fun Q => Classical.choice (hchild Q)
      let C : R → BudgetTree U E k w := fun Q => (G Q).tree
      have hst : ∀ Q : R, (C Q).stem = child t Q.val := fun Q => (G Q).stem_eq
      let C0 := BudgetTree.graft t (T.minBudget t) R hr (fun Q hQ => T.arity t ht Q (hR hQ)) (wf t) C hst
      have hC0 : C0.Stronger T :=
        BudgetTree.graft_stronger T t ht (T.minBudget t) R hr (fun Q hQ => T.arity t ht Q (hR hQ)) (wf t) hR C hst
          (fun Q => (G Q).stronger)
      refine ⟨⟨C0,rfl,hC0,?_⟩⟩
      intro b hb
      obtain ⟨h,bvalid⟩ := graft_branch_tail C hst hb
      let Q : R := ⟨b 0,h⟩
      let b' := fun n => b (n+1)
      obtain ⟨n,F,hF,hstrong,hD,hunif,hbefore,hdesc⟩ := (G Q).leaf b' bvalid
      have hstem : F.stem = C0.stem++branchPrefix b (n+1) := by
        rw [branchPrefix_head,hF,show (G Q).tree.stem = child t Q.val from hst Q]
        simp [C0,BudgetTree.graft,child,Q,b',List.append_assoc]
      refine ⟨n+1,F,hstem,hstrong,hD,hunif,?_,?_⟩
      · intro i hi
        cases i with
        | zero =>
            change graftMin t (T.minBudget t) C (t++[]) = T.minBudget (t++[])
            simpa using graftMin_self t (T.minBudget t) C
        | succ i =>
            have hprefix : child t Q.val <+: t++branchPrefix b (i+1) := by
              rw [branchPrefix_head]
              exact ⟨branchPrefix b' i,by simp [child,Q,b',List.append_assoc]⟩
            change graftMin t (T.minBudget t) C (t++branchPrefix b (i+1)) =
              T.minBudget (t++branchPrefix b (i+1))
            rw [graftMin_child _ C Q hprefix]
            have heq : t++branchPrefix b (i+1) = (G Q).tree.stem++branchPrefix b' i := by
              rw [branchPrefix_head,(G Q).stem_eq]
              simp [child,Q,b',List.append_assoc]
            rw [heq]
            exact hbefore i (by omega)
      · intro u hu
        have hprefix : child t Q.val <+: F.stem := by
          rw [hF,(G Q).stem_eq]
          exact List.prefix_append _ _
        have hu' := hprefix.trans hu
        change graftSucc t C u = F.succ u ∧ graftMin t (T.minBudget t) C u = F.minBudget u
        rw [graftSucc_child C Q hu',graftMin_child _ C Q hu']
        exact hdesc u hu

/-- Complete actual budgeted dense-front lemma for a genuine rich packet
condition. The resulting tree is pure and has a branchwise explicit
uniform-budget dense-subtree front. -/
theorem BudgetTree.budgeted_dense_front {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    (T : BudgetTree U E k w) (D : BudgetTree U E k w → Prop)
    (dense : ∀ P, ∃ Q, Q.Stronger P ∧ D Q)
    (downward : ∀ P Q, Q.Stronger P → D P → D Q)
    (wf : ∀ t, w t < ∞) {ε : ℝ≥0∞} (he : 0 < ε) :
    Nonempty (GraftedFront T D ε T.stem) := by
  obtain ⟨W⟩ := T.dense_front hu hs D dense downward he
  exact W.graft_actual T D ε wf Reach.root

/-- If every dense condition has a finite-valued decision, the same
actual front construction can select ONE decision for the entire
well-founded front. -/
theorem BudgetTree.budgeted_finite_front {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    (T : BudgetTree U E k w) {α : Type*} [Finite α] [Nonempty α]
    (Decides : α → BudgetTree U E k w → Prop)
    (dense : ∀ P, ∃ Q, Q.Stronger P ∧ ∃ v, Decides v Q)
    (downward : ∀ P Q, Q.Stronger P → ∀ v, Decides v P → Decides v Q)
    (wf : ∀ t, w t < ∞) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ v, Nonempty (GraftedFront T (Decides v) ε T.stem) := by
  classical
  have hd : ∀ P Q, Q.Stronger P → (∃ v, Decides v P) → ∃ v, Decides v Q := by
    intro P Q h hP
    obtain ⟨v,hv⟩ := hP
    exact ⟨v,downward P Q h v hv⟩
  obtain ⟨W⟩ := T.dense_front hu hs (fun P => ∃ v, Decides v P) dense hd he
  have hstop : ∀ t, T.Stop (fun P => ∃ v, Decides v P) ε t →
      ∃ v, T.Stop (Decides v) ε t := by
    intro t h
    obtain ⟨P,heq,hstrong,⟨v,hv⟩,hb⟩ := h
    exact ⟨v,P,heq,hstrong,hv,hb⟩
  have hconvert : ∀ {t}, FrontWitness U E k T.minBudget T.succ
      (T.Stop (fun P => ∃ v, Decides v P) ε) t →
      Nonempty (FrontWitness U E k T.minBudget T.succ
        (fun t => ∃ v, T.Stop (Decides v) ε t) t) := by
    intro t W
    induction W with
    | stop h => exact ⟨FrontWitness.stop (hstop _ h)⟩
    | split R hR hr W ih =>
        exact ⟨FrontWitness.split R hR hr (fun Q => Classical.choice (ih Q))⟩
  obtain ⟨W'⟩ := hconvert W
  obtain ⟨v,⟨Wv⟩⟩ := W'.homogeneous_value hu hs (fun v t => T.Stop (Decides v) ε t)
  exact ⟨v,Wv.graft_actual T (Decides v) ε wf Reach.root⟩

#print axioms FrontWitness.graft_actual
#print axioms BudgetTree.budgeted_dense_front
#print axioms BudgetTree.budgeted_finite_front

end Formalizations.MeetingMADNegative


