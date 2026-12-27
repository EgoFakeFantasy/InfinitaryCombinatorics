import Formalizations.MeetingMADNegative.FrontPredense

/-!
# Node-dependent pure level refinement

The callback is a genuine pure condition with a budgeted front at
each target node. The simultaneous level refinement keeps all
earlier literal successors and inherits the requested local read at
every node of the selected level.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal

/-- Forget a leaf's decision predicate, retaining its actual budget
receipt. -/
def GraftedFront.forget {U E k w} {T : BudgetTree U E k w}
    {D : BudgetTree U E k w → Prop} {ε : ℝ≥0∞} {t : Node}
    (G : GraftedFront T D ε t) : GraftedFront T (fun _ => True) ε t where
  tree := G.tree
  stem_eq := G.stem_eq
  stronger := G.stronger
  leaf b hb := by
    obtain ⟨n,Q,hQ,hstr,_,hbudget,hbefore,hdesc⟩ := G.leaf b hb
    exact ⟨n,Q,hQ,hstr,trivial,hbudget,hbefore,hdesc⟩

theorem BudgetTree.level_pure_refinement {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (Result : BudgetTree U E k w → Prop)
    (pureMono : ∀ P Q, Q.Stronger P → Q.stem=P.stem → Result P → Result Q)
    {ε : ℝ≥0∞}
    (base : ∀ P, ∃ G : GraftedFront P (fun _ => True) ε P.stem, Result G.tree)
    (wf : ∀ t, w t < ∞)
    (level : ℕ) (T : BudgetTree U E k w) :
    ∃ G : LevelReceipt T (fun _ => True) ε level,
      ∀ t, ∀ ht : Reach G.tree.succ G.tree.stem t,
        t.length = G.tree.stem.length+level →
        Result (G.tree.restrictStem t ht) := by
  classical
  induction level generalizing T with
  | zero =>
      obtain ⟨G,hG⟩ := base T
      let R : LevelReceipt T (fun _ => True) ε 0 :=
        { tree := G.tree
          stem_eq := G.stem_eq
          stronger := G.stronger
          early := by
            intro t ht hlen
            obtain ⟨p,hp,_⟩ := ht.path
            rw [hp,List.length_append] at hlen
            omega
          leaf := by
            intro b hb
            obtain ⟨n,Q,hQ,hstrong,hD,hunif,hbefore,hdesc⟩ := G.leaf b hb
            exact ⟨n,Nat.zero_le _,Q,hQ,hstrong,hD,hunif,hbefore,hdesc⟩ }
      refine ⟨R,?_⟩
      intro t ht hlen
      have he : t = G.tree.stem :=
        (ht.prefix.eq_of_length (by simpa using hlen.symm)).symm
      exact pureMono G.tree _ (G.tree.restrictStem_stronger _ ht) he hG
  | succ level ih =>
      let t := T.stem
      let R := T.succ t
      have hr := T.localRich t Reach.root
      let P (Q : R) := T.restrictStem (child t Q.val) (Reach.next Reach.root Q.property)
      have hG : ∀ Q : R, ∃ G : LevelReceipt (P Q) (fun _ => True) ε level,
          ∀ u, ∀ hu : Reach G.tree.succ G.tree.stem u,
            u.length=G.tree.stem.length+level → Result (G.tree.restrictStem u hu) :=
        fun Q => ih (P Q)
      choose G hread using hG
      let C : ∀ Q : R, BudgetTree U E k w := fun Q => (G Q).tree
      have hst : ∀ Q : R, (C Q).stem = child t Q.val := fun Q => (G Q).stem_eq
      let C0 := BudgetTree.graft t (T.minBudget t) R hr
        (fun Q hQ => T.arity t Reach.root Q hQ) (wf t) C hst
      have hC0 : C0.Stronger T :=
        BudgetTree.graft_stronger T t Reach.root (T.minBudget t) R hr
          (fun Q hQ => T.arity t Reach.root Q hQ) (wf t) Set.Subset.rfl C hst
          (fun Q => (G Q).stronger.trans (T.restrictStem_stronger _ _))
      let G0 : LevelReceipt T (fun _ => True) ε (level+1) :=
        { tree := C0
          stem_eq := rfl
          stronger := hC0
          early := by
            intro u hu hlen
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
          leaf := by
            intro b hb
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
              exact hdesc u hu }
      refine ⟨G0,?_⟩
      intro u hu hlen
      have hu' : Reach (graftSucc t C) t u := hu
      rcases graft_reach_cases C hst hu' with he | ⟨Q,hQ⟩
      · change u.length=t.length+(level+1) at hlen
        rw [he] at hlen
        omega
      · have hlen' : u.length=(C Q).stem.length+level := by
          rw [hst Q]
          change u.length=t.length+(level+1) at hlen
          simp [child,List.length_append]
          omega
        have htarget := hread Q u hQ hlen'
        have hp : child t Q.val <+: u := (hst Q) ▸ hQ.prefix
        have hstronger : (G0.tree.restrictStem u hu).Stronger
            ((C Q).restrictStem u hQ) := by
          refine ⟨Reach.root,?_⟩
          intro v hv
          have hvp := hp.trans hv.prefix
          change graftSucc t C v ⊆ (C Q).succ v
          rw [graftSucc_child C Q hvp]
        exact pureMono _ _ hstronger rfl htarget

#print axioms BudgetTree.level_pure_refinement

end Formalizations.MeetingMADNegative

