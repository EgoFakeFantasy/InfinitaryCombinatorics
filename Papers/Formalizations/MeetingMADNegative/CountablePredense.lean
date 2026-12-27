import Formalizations.MeetingMADNegative.FrontPredense

/-!
# Countably many actual selected leaf conditions

For every potential leaf node choose one condition with the literal
descendant equality receipt. The node universe is countable, so the
selected dense witnesses form a countable ground set. This is the
predensity input used in the countable-model properness argument.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal

theorem BudgetTree.countable_predense_leaves {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ Filter.atTop)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (D : BudgetTree U E k w → Prop)
    (leaf : ∀ b, IsPacketBranch T.succ T.stem b →
      ∃ n : ℕ, ∃ Q : BudgetTree U E k w,
        Q.stem = T.stem++branchPrefix b n ∧ D Q ∧
        ∀ t, Q.stem <+: t → T.succ t = Q.succ t) :
    ∃ F : Set (BudgetTree U E k w), F.Countable ∧ (∀ Q ∈ F, D Q) ∧
      ∀ P, P.Stronger T → ∃ P' Q : BudgetTree U E k w,
        P'.Stronger P ∧ P'.Stronger Q ∧ Q ∈ F := by
  classical
  let L (t : Node) : Prop := ∃ Q : BudgetTree U E k w,
    Q.stem=t ∧ D Q ∧ ∀ u, t <+: u → T.succ u = Q.succ u
  let I := {t : Node // L t}
  choose Q hstem hD hdesc using (fun i : I => i.property)
  let F := Set.range Q
  refine ⟨F,Set.countable_range Q,?_,?_⟩
  · rintro x ⟨i,rfl⟩
    exact hD i
  · intro P hP
    apply T.predense_of_branch_leaf hu (fun Q => Q∈F) _ P hP
    intro b hb
    obtain ⟨n,Q₀,hQ,hDQ,hdescQ⟩ := leaf b hb
    let t := T.stem++branchPrefix b n
    let i : I := ⟨t,Q₀,hQ,hDQ,fun u hu => hdescQ u (hQ.symm ▸ hu)⟩
    exact ⟨n,Q i,hstem i,⟨i,rfl⟩,fun u hu => hdesc i u (hstem i ▸ hu)⟩

theorem LevelReceipt.countable_predense {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ Filter.atTop)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    {T : BudgetTree U E k w} {D : BudgetTree U E k w → Prop}
    {ε : ℝ≥0∞} {n : ℕ} (G : LevelReceipt T D ε n) :
    ∃ F : Set (BudgetTree U E k w), F.Countable ∧ (∀ Q ∈ F, D Q) ∧
      ∀ P, P.Stronger G.tree → ∃ P' Q : BudgetTree U E k w,
        P'.Stronger P ∧ P'.Stronger Q ∧ Q ∈ F := by
  apply G.tree.countable_predense_leaves hu D
  intro b hb
  obtain ⟨i,_,Q,hQ,_,hD,_,_,hdesc⟩ := G.leaf b hb
  exact ⟨i,Q,hQ,hD,fun t ht => (hdesc t ht).1⟩

#print axioms BudgetTree.countable_predense_leaves
#print axioms LevelReceipt.countable_predense

end Formalizations.MeetingMADNegative
