import InfinitaryCombinatorics.Forcing.PredictorNames

/-! The predictor answering from the earliest real with the specified
prefix. The earliest index can vary between Boolean regions. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Predictors
variable {B : Type} [CompleteBooleanAlgebra B]

/-- Select a digit from the least active row, using an arbitrary
answer where no row is active. -/
theorem priority (u : ℕ → B) {x : ℕ → ℕ → B} (hx : PartitionName x) :
    ∃ w : ℕ → B, (⨆ a, w a) = ⊤ ∧ (∀ a b, a ≠ b → w a ⊓ w b = ⊥) ∧
      ∀ i a, u i ⊓ w a ≤ ⨆ j ≤ i, u j ⊓ x j a := by
  let first (i : ℕ) := u i ⊓ (⨆ j < i, u j)ᶜ
  let out (a : ℕ) := (⨆ i, u i)ᶜ ⊔ ⨆ i, first i ⊓ x i a
  have total : (⨆ a, out a) = ⊤ := by
    have sub (i : ℕ) : u i ≤ ⨆ a, out a := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        have l : (⨆ j < i, u j) ≤ ⨆ a, out a :=
          iSup_le fun j => iSup_le fun hj => ih j hj
        have r : first i ≤ ⨆ a, out a := by
          have e : first i = ⨆ a, first i ⊓ x i a := by
            rw [← inf_iSup_eq,hx.1,inf_top_eq]
          exact e.le.trans (iSup_mono fun a => le_sup_of_le_right (le_iSup (fun j => first j ⊓ x j a) i))
        exact (sup_inf_inf_compl (x := u i) (y := ⨆ j < i, u j)).symm.le.trans
          (sup_le (inf_le_right.trans l) r)
    exact top_unique (sup_compl_eq_top.symm.le.trans
      (sup_le (iSup_le sub) (le_iSup_of_le 0 le_sup_left)))
  obtain ⟨w,le,full,dis⟩ := refine_cover out total
  refine ⟨w,full,dis,fun i a => (inf_le_inf_left _ (le a)).trans ?_⟩
  unfold out
  rw [inf_sup_left,inf_iSup_eq]
  refine sup_le ?_ (iSup_le fun j => ?_)
  · exact ((inf_le_inf_right _ (le_iSup u i)).trans inf_compl_eq_bot.le).trans bot_le
  rcases le_or_gt j i with l | l
  · exact le_iSup_of_le j (le_iSup_of_le l
      (inf_le_right.trans (inf_le_inf_right _ inf_le_left)))
  have zero : u i ⊓ (first j ⊓ x j a) ≤ (⨆ k < j, u k) ⊓ (⨆ k < j, u k)ᶜ :=
    le_inf (inf_le_left.trans (le_iSup_of_le i (le_iSup_of_le l le_rfl)))
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
  exact (zero.trans inf_compl_eq_bot.le).trans bot_le

/-- A finite list of competitors can be settled below a nonzero
condition. Each agrees with the target there, or has already diverged. -/
theorem settle (x : ℕ → ℕ → ℕ → B) (hx : ∀ i, PartitionName (x i))
    (i m : ℕ) {p : B} (pos : p ≠ ⊥) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ k, ∀ n ≥ k, ∀ (s : Fin n → ℕ) a, ∀ j < m,
      q ⊓ prefixValue (x i) s ⊓ x i n a ⊓ prefixValue (x j) s ≤ x j n a := by
  induction m with
  | zero => exact ⟨p,le_rfl,pos,0,fun _ _ _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨q,qp,nz,k,ok⟩ := ih
    by_cases same : ∀ n a, q ⊓ x i n a ≤ x m n a
    · refine ⟨q,qp,nz,k,fun n hn s a j hj => ?_⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
      · exact inf_le_left.trans ((inf_le_inf_right _ inf_le_left).trans (same n a))
      exact ok n hn s a j lt
    push Not at same
    obtain ⟨t,b,bad⟩ := same
    let r := q ⊓ x i t b ⊓ (x m t b)ᶜ
    have live : r ≠ ⊥ := by
      intro h
      apply bad
      exact (sup_inf_inf_compl (x := q ⊓ x i t b) (y := x m t b)).symm.le.trans
        (sup_le inf_le_right (h.le.trans bot_le))
    have rq : r ≤ q := inf_le_left.trans inf_le_left
    refine ⟨r,rq.trans qp,live,max k (t+1),fun n hn s a j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with eq | lt
    · subst j
      let d : Fin n := ⟨t,(le_max_right _ _).trans hn⟩
      by_cases e : s d = b
      · have u : prefixValue (x m) s ≤ x m t b := (iInf_le _ d).trans_eq (congrArg (x m t) e)
        exact (le_inf (inf_le_right.trans u) (inf_le_left.trans (inf_le_left.trans
          (inf_le_left.trans inf_le_right)))).trans (inf_compl_eq_bot.le.trans bot_le)
      have u : r ⊓ prefixValue (x i) s = ⊥ :=
        bot_unique ((inf_le_inf (inf_le_left.trans inf_le_right) (iInf_le _ d)).trans
          ((hx i).2 t b (s d) (Ne.symm e)).le)
      rw [u,bot_inf_eq,bot_inf_eq]
      exact bot_le
    exact (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ rq))).trans
      (ok n ((le_max_left _ _).trans hn) s a j lt)

end Predictors


end InfinitaryCombinatorics.Forcing
