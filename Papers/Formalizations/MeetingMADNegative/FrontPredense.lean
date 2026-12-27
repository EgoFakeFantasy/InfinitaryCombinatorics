import Formalizations.MeetingMADNegative.LevelRefinement
import Formalizations.MeetingMADNegative.InitialCondition

/-!
# The actual selected dense front is predense below the grafted tree

The proof starts from an arbitrary stronger condition, follows an
actual branch of it, and restricts at a genuine descendant of the
selected leaf. No generic branch or compatibility of unrelated
conditions is assumed.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal

theorem Reach.prefix {S : Node → Set Packet} {root u : Node}
    (h : Reach S root u) : root <+: u := by
  obtain ⟨p,rfl,_⟩ := h.path
  exact List.prefix_append _ _

theorem Reach.from_prefix {S : Node → Set Packet} {root u v : Node}
    (hu : Reach S root u) (hv : Reach S root v) (h : u <+: v) :
    Reach S u v := by
  obtain ⟨p,he,hp⟩ := hu.path
  obtain ⟨q,hq,hqv⟩ := hv.path
  obtain ⟨r,hr⟩ := h
  have h' : q = p++r := by
    apply List.append_cancel_left (as := root)
    simpa [he,hq,List.append_assoc] using hr.symm
  rw [h'] at hqv
  have hvalid := (validPath_append p r).mp hqv |>.2
  have hreach := Reach.extend_path (Reach.root : Reach S u u) (he.symm ▸ hvalid)
  exact hr ▸ hreach

theorem Reach.congr_desc {S S' : Node → Set Packet} {root u : Node}
    (h : Reach S root u) (heq : ∀ t, root <+: t → S t = S' t) :
    Reach S' root u := by
  obtain ⟨p,rfl,hp⟩ := h.path
  exact Reach.extend_path Reach.root ((ValidPath.congr_desc heq p).mp hp)

/-- A general actual branch-leaf receipt implies predensity. -/
theorem BudgetTree.predense_of_branch_leaf {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ Filter.atTop)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (D : BudgetTree U E k w → Prop)
    (leaf : ∀ b, IsPacketBranch T.succ T.stem b →
      ∃ n : ℕ, ∃ Q : BudgetTree U E k w,
        Q.stem = T.stem++branchPrefix b n ∧ D Q ∧
        ∀ t, Q.stem <+: t → T.succ t = Q.succ t)
    (P : BudgetTree U E k w) (hP : P.Stronger T) :
    ∃ P' Q : BudgetTree U E k w, P'.Stronger P ∧ P'.Stronger Q ∧ D Q := by
  obtain ⟨b,hb⟩ := P.exists_branch hu
  obtain ⟨p,hp,hvp⟩ := hP.1.path
  have hbT : IsPacketBranch T.succ P.stem b := fun n =>
    (hb n).restrict Reach.root hP.2
  have hbT' : IsPacketBranch T.succ (T.stem++p) b := hp ▸ hbT
  let b₀ := appendBranch p b
  have hb₀ : IsPacketBranch T.succ T.stem b₀ := appendBranch_valid hvp hbT'
  obtain ⟨n,Q,hQ,hD,hdesc⟩ := leaf b₀ hb₀
  let u := P.stem++branchPrefix b n
  have huP : Reach P.succ P.stem u := Reach.extend_path Reach.root (hb n)
  have huT := hP.reach huP
  have hQreach : Reach T.succ T.stem Q.stem := by
    rw [hQ]
    exact Reach.extend_path Reach.root (hb₀ n)
  have hprefix : Q.stem <+: u := by
    have hlong : T.stem++branchPrefix b₀ (p.length+n) = u := by
      rw [appendBranch_prefix,← List.append_assoc,← hp]
    have hshort := branchPrefix_prefix b₀ (show n ≤ p.length+n by omega)
    rw [hQ,← hlong]
    obtain ⟨r,hr⟩ := hshort
    exact ⟨r,by simpa [List.append_assoc] using congrArg (fun l => T.stem++l) hr⟩
  have huQ : Reach Q.succ Q.stem u := (hQreach.from_prefix huT hprefix).congr_desc hdesc
  let P' := P.restrictStem u huP
  refine ⟨P',Q,P.restrictStem_stronger u huP,⟨huQ,?_⟩,hD⟩
  intro t ht
  have hprefix' : Q.stem <+: t := hprefix.trans ht.prefix
  change P.succ t ⊆ Q.succ t
  rw [← hdesc t hprefix']
  exact hP.2 t (huP.trans_same ht)

theorem GraftedFront.predense {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ Filter.atTop)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    {T : BudgetTree U E k w} {D : BudgetTree U E k w → Prop}
    {ε : ℝ≥0∞} {t : Node}
    (G : GraftedFront T D ε t)
    (P : BudgetTree U E k w) (hP : P.Stronger G.tree) :
    ∃ P' Q : BudgetTree U E k w, P'.Stronger P ∧ P'.Stronger Q ∧ D Q := by
  apply G.tree.predense_of_branch_leaf hu D _ P hP
  intro b hb
  obtain ⟨n,Q,hQ,_,hD,_,_,hdesc⟩ := G.leaf b hb
  exact ⟨n,Q,hQ,hD,fun t ht => (hdesc t ht).1⟩

theorem LevelReceipt.predense {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ Filter.atTop)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    {T : BudgetTree U E k w} {D : BudgetTree U E k w → Prop}
    {ε : ℝ≥0∞} {n : ℕ}
    (G : LevelReceipt T D ε n)
    (P : BudgetTree U E k w) (hP : P.Stronger G.tree) :
    ∃ P' Q : BudgetTree U E k w, P'.Stronger P ∧ P'.Stronger Q ∧ D Q := by
  apply G.tree.predense_of_branch_leaf hu D _ P hP
  intro b hb
  obtain ⟨i,_,Q,hQ,_,hD,_,_,hdesc⟩ := G.leaf b hb
  exact ⟨i,Q,hQ,hD,fun t ht => (hdesc t ht).1⟩

#print axioms BudgetTree.predense_of_branch_leaf
#print axioms GraftedFront.predense
#print axioms LevelReceipt.predense

end Formalizations.MeetingMADNegative


