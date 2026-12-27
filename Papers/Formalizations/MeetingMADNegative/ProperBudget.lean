import Formalizations.MeetingMADNegative.BooleanPacket
import Formalizations.MeetingMADNegative.CountablePredense
import InfinitaryCombinatorics.Forcing.Master

/-!
# Actual properness on a club of countable traces

For each dense set, condition and level, preselect one budgeted level
refinement with countably many genuine witnesses in the dense set.
The club traces are closed under these countable operations. Real
countable fusion gives the master condition for every requirement.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

theorem BudgetTree.proper_on_club {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (wf : ∀ t, w t < ∞) :
    ProperOnClub (BudgetTree U E k w) := by
  classical
  let Tree := BudgetTree U E k w
  let Dense := {D : Set Tree // DenseInOrder D}
  let Op (D : Set Tree) (T : Tree) := ∃ Q ∈ D, T≤Q
  obtain ⟨δ,hδ,hδsum⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  let ε : ℕ → ℝ≥0∞ := fun j => δ j
  have hε (j : ℕ) : 0 < ε j := ENNReal.coe_pos.mpr (hδ j)
  have hεsum : (∑' j, ε j) < ∞ := hδsum.trans ENNReal.one_lt_top
  have hG : ∀ (D : Dense) (P : Tree) (j : ℕ),
      Nonempty (LevelReceipt P (Op D.val) (ε j) j) := by
    intro D P j
    have hdense : ∀ T : Tree, ∃ Q, Q.Stronger T ∧ Op D.val Q := by
      intro T
      obtain ⟨Q,hQT,hQD⟩ := D.property T
      exact ⟨Q,hQT,Q,hQD,le_rfl⟩
    have hdown : ∀ P Q : Tree, Q.Stronger P → Op D.val P → Op D.val Q := by
      intro P Q hQ hP
      obtain ⟨T,hT,hPT⟩ := hP
      exact ⟨T,hT,hQ.trans hPT⟩
    exact P.level_dense_refinement hu hs (Op D.val) hdense hdown wf (hε j) j
  let G (D : Dense) (P : Tree) (j : ℕ) : LevelReceipt P (Op D.val) (ε j) j :=
    Classical.choice (hG D P j)
  have hF : ∀ (D : Dense) (P : Tree) (j : ℕ),
      ∃ F : Set Tree, F.Countable ∧ F ⊆ D.val ∧
        ∀ R ≤ (G D P j).tree, ∃ Q ∈ F, Compatible R Q := by
    intro D P j
    obtain ⟨F₀,hcount,hF₀,hPred⟩ := (G D P j).countable_predense hu
    choose A hA hFA using (fun Q : F₀ => hF₀ Q.val Q.property)
    let F := Set.range A
    have : Countable F₀ := hcount.to_subtype
    refine ⟨F,Set.countable_range A,?_ ,?_⟩
    · rintro Q ⟨q,rfl⟩
      exact hA q
    · intro R hR
      obtain ⟨R',Q,hR',hR'Q,hQ⟩ := hPred R hR
      exact ⟨A ⟨Q,hQ⟩,⟨⟨Q,hQ⟩,rfl⟩,R',hR',hR'Q.trans (hFA ⟨Q,hQ⟩)⟩
  choose F hcount hsub hpred using hF
  let W (D : Set Tree) (P : Tree) : Set Tree :=
    if hd : DenseInOrder D then ⋃ j, insert (G ⟨D,hd⟩ P j).tree (F ⟨D,hd⟩ P j)
    else ∅
  have hWsmall : ∀ D P, (W D P).Countable := by
    intro D P
    by_cases hd : DenseInOrder D
    · unfold W
      rw [dite_eq_left hd]
      exact Set.countable_iUnion (fun j => (hcount ⟨D,hd⟩ P j).insert _)
    · simp [W,hd]
  let C (M : Set Tree) (D : Set (Set Tree)) :=
    ClosedTrace W M D ∧ Set.univ ∈ D
  have hC : ClubTraces C := by
    have hbase := closedTrace_club hWsmall
    refine ⟨fun M D h => hbase.1 M D h.1,?_ ,?_⟩
    · intro A hA D hD
      obtain ⟨M,D',hM,hD',hcl⟩ := hbase.2.1 A hA (insert Set.univ D) (hD.insert _)
      exact ⟨M,D',hM,(Set.subset_insert _ _).trans hD',hcl,hD' (Set.mem_insert _ _)⟩
    · intro M D hM hD h
      exact ⟨hbase.2.2 M D hM hD (fun n => (h n).1),
        Set.mem_iUnion.mpr ⟨0,(h 0).2⟩⟩
  refine ⟨C,hC,?_⟩
  intro M D h p hp
  obtain ⟨d,hd,onto⟩ := enumerate_dense h.1.2.1
  let d' (j : ℕ) : Dense := ⟨d j,(hd j).1⟩
  have hD (j : ℕ) : d j ∈ D := by
    rcases (hd j).2 with he | he
    · rw [he]
      exact h.2
    · exact he
  let trees : ℕ → Tree := Nat.rec p (fun j P => (G (d' j) P j).tree)
  have hstep (j : ℕ) : trees (j+1) = (G (d' j) (trees j) j).tree := rfl
  have hstem (j : ℕ) : (trees j).stem=p.stem := by
    induction j with
    | zero => rfl
    | succ j ih => rw [hstep,(G (d' j) (trees j) j).stem_eq,ih]
  have hGstem (j : ℕ) : (G (d' j) (trees j) j).tree.stem=p.stem :=
    (G (d' j) (trees j) j).stem_eq.trans (hstem j)
  have hstrong (j : ℕ) : (trees (j+1)).Stronger (trees j) :=
    (G (d' j) (trees j) j).stronger
  have hWmem (j : ℕ) (P : Tree) :
      insert (G (d' j) P j).tree (F (d' j) P j) ⊆ W (d j) P := by
    unfold W
    rw [dite_eq_left (hd j).1]
    exact Set.subset_iUnion (fun j' => insert (G (d' j) P j').tree (F (d' j) P j')) j
  have hmem (j : ℕ) : trees j ∈ M := by
    induction j with
    | zero => exact hp
    | succ j ih =>
      exact h.1.2.2 (d j) (hD j) (trees j) ih
        (hWmem j (trees j) (Set.mem_insert _ _))
  let schedule : BudgetFusionSchedule p.stem :=
    { trees := trees
      stem_eq := hstem
      stronger := hstrong
      earlier := by
        intro j t ht hlen
        have ht' : Reach (G (d' j) (trees j) j).tree.succ (G (d' j) (trees j) j).tree.stem t :=
          (hstem (j+1)).symm ▸ ht
        have hlen' : t.length < (G (d' j) (trees j) j).tree.stem.length+j := by
          simpa only [hGstem j] using hlen
        exact ((G (d' j) (trees j) j).early t ht' hlen').1
      budget := ε
      budgetFinite := hεsum
      receipt := by
        intro j b hb
        have hb' : IsPacketBranch (G (d' j) (trees j) j).tree.succ
            (G (d' j) (trees j) j).tree.stem b := (hstem (j+1)).symm ▸ hb
        have h := (G (d' j) (trees j) j).cost_receipt b hb'
        rw [hGstem j] at h
        exact h }
  let S := schedule.fusion
  refine ⟨S,schedule.fusion_stronger 0,?_⟩
  intro D₀ hD₀ dense R hRS
  obtain ⟨j,hj⟩ := onto D₀ hD₀ dense
  obtain ⟨Q,hQ,cmp⟩ := hpred (d' j) (trees j) j R
    (hRS.trans (schedule.fusion_stronger (j+1)))
  exact ⟨Q,⟨hj ▸ hsub (d' j) (trees j) j hQ,
    h.1.2.2 (d j) (hD j) (trees j) (hmem j)
      (hWmem j (trees j) (Set.mem_insert_of_mem _ hQ))⟩,cmp⟩

#print axioms BudgetTree.proper_on_club
end Formalizations.MeetingMADNegative
