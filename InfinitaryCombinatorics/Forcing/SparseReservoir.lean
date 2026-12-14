import InfinitaryCombinatorics.Forcing.SplitNames
import InfinitaryCombinatorics.Forcing.BaireNames
import InfinitaryCombinatorics.Forcing.Reading

/-! Boolean greedy thinning. Keep a candidate if it is beyond every
bound imposed by previously kept points. Were the selected tail empty,
a single finite decision would bound all remaining requirements. -/
namespace InfinitaryCombinatorics.Forcing.RelativeMathias
open Set


variable {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → ℕ → B}

private theorem finite_decisions (hv : PartitionName v) (k : ℕ) {b : B} (nz : b ≠ ⊥) :
    ∃ q ≤ b, q ≠ ⊥ ∧ ∃ m, ∀ n < k, ∀ a > m, q ⊓ v n a = ⊥ := by
  induction k with
  | zero => exact ⟨b,le_rfl,nz,0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨q,l,h,m,bound⟩ := ih
    obtain ⟨c,pos⟩ := hv.possible h k
    refine ⟨_,inf_le_left.trans l,pos,max m c,fun n nk a ha => ?_⟩
    rcases (Nat.le_of_lt_succ nk).eq_or_lt with rfl | lt
    · exact bot_unique ((inf_le_inf_right _ inf_le_right).trans_eq
        (hv.2 _ c a ((le_max_right _ _).trans_lt ha).ne))
    exact bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq
      (bound _ lt _ ((le_max_left _ _).trans_lt ha)))

theorem thin_sparse (x : ℕ → B) (hv : PartitionName v) :
    ∃ y ≤ x, infiniteValue x ≤ infiniteValue y ∧
      ∀ i j, i < j → ∀ n ≤ i, ∀ a > j, y i ⊓ y j ≤ (v n a)ᶜ := by
  let step (j : ℕ) (prev : ∀ i, i < j → B) :=
    x j ⊓ ⨅ i, ⨅ h : i < j, ⨅ n ≤ i, ⨅ a > j, (prev i h ⊓ v n a)ᶜ
  let y : ℕ → B := wellFounded_lt.fix step
  have eq j : y j = x j ⊓ ⨅ i < j, ⨅ n ≤ i, ⨅ a > j, (y i ⊓ v n a)ᶜ :=
    WellFounded.fix_eq _ _ _
  have sub j := (eq j).le.trans inf_le_left
  refine ⟨y,sub,le_iInf fun k => ?_,fun i j ij n ni a ja => ?_⟩
  · rw [← compl_compl (⨆ j ≥ k, y j),le_compl_iff_disjoint_right,disjoint_iff]
    by_contra pos
    obtain ⟨q,l,nz,m,h⟩ := finite_decisions hv k pos
    obtain ⟨j,hit⟩ := compatible_piece nz ((l.trans inf_le_left).trans (iInf_le _ (max k m)))
    obtain ⟨hj,hit⟩ := positive_inf_join hit
    obtain ⟨kj,mj⟩ := max_le_iff.mp hj
    have avoid (i) (ki : k ≤ i) : q ⊓ y i = ⊥ :=
      disjoint_iff.mp (le_compl_iff_disjoint_right.mp ((l.trans inf_le_right).trans
        (compl_le_compl (le_iSup_of_le i (le_iSup_of_le ki le_rfl)))))
    have take : q ⊓ x j ≤ y j := by
      refine le_trans ?_ (eq j).ge
      refine le_inf inf_le_right (le_iInf fun i => le_iInf fun _ =>
        le_iInf fun n => le_iInf fun ni => le_iInf fun a => le_iInf fun ja => ?_)
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff.mpr
      rcases lt_or_ge i k with ik | ki
      · exact bot_unique ((inf_le_inf inf_le_left inf_le_right).trans_eq
          (h n (ni.trans_lt ik) a (mj.trans_lt ja)))
      exact bot_unique ((inf_le_inf inf_le_left inf_le_left).trans_eq (avoid i ki))
    exact hit (bot_unique ((le_inf inf_le_left take).trans_eq (avoid j kj)))
  have l : y j ≤ (y i ⊓ v n a)ᶜ :=
    ((eq j).le.trans inf_le_right).trans ((iInf_le _ i).trans ((iInf_le _ ij).trans
      ((iInf_le _ n).trans ((iInf_le _ ni).trans ((iInf_le _ a).trans (iInf_le _ ja))))))
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  rw [inf_comm (y i),inf_assoc]
  exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp l)

end InfinitaryCombinatorics.Forcing.RelativeMathias
