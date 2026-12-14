import InfinitaryCombinatorics.Forcing.IndependentNames

/-! Extend a small independent family by one generator and take
care of a prescribed subset name at the same time. The new generator
agrees with that name exactly where the name splits all old cells.
A common splitter from the lower bound for 𝔯 fills the complement. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Independent
variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal}

theorem local_infinite {p : B} {a b : ℕ → B}
    (l : p ≤ infiniteValue a) (agree : ∀ n, p ⊓ a n ≤ b n) :
    p ≤ infiniteValue b := by
  refine le_iInf fun k => ?_
  have h : p ≤ ⨆ n ≥ k, a n := l.trans (iInf_le _ k)
  calc
    p = p ⊓ (⨆ n ≥ k, a n) := (inf_eq_left.mpr h).symm
    _ ≤ _ := by
      rw [inf_iSup₂_eq]
      exact iSup_mono fun n => iSup_mono fun _ => agree n

theorem transfer_splits {p : B} {a s w : ℕ → B} (l : p ≤ splits a s)
    (agree : ∀ n, p ⊓ s n = p ⊓ w n) : p ≤ splits a w := by
  refine le_inf (local_infinite (l.trans inf_le_left) fun n => ?_)
    (local_infinite (l.trans inf_le_right) fun n => ?_)
  · rw [inf_left_comm,agree]
    exact inf_le_inf_left _ inf_le_right
  rw [inf_left_comm]
  apply inf_le_inf_left
  apply le_compl_iff_disjoint_right.mpr
  rw [disjoint_iff,inf_right_comm,← agree,inf_assoc,inf_compl_eq_bot,inf_bot_eq]

theorem extend (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (unc : ℵ₀ < κ) {F : Set (ℕ → B)} (small : #F < κ) (s : ℕ → B) :
    ∃ w, Free F → Free (insert w F) ∧
      (⨅ a ∈ Cells (insert w F), splits a s) = ⊥ := by
  classical
  by_cases ok : Free F
  · have cnt := (count F).trans_lt (max_lt unc small)
    obtain ⟨t,_,ht⟩ := r.2 (Cells F) cnt (fun a => a.val) (fun a => ok _ a.property)
    let p := ⨅ a ∈ Cells F, splits a s
    let w n := (p ⊓ s n) ⊔ (pᶜ ⊓ t n)
    have left (n) : p ⊓ s n = p ⊓ w n := by simp [w,inf_sup_left,← inf_assoc]
    have right (n) : pᶜ ⊓ t n = pᶜ ⊓ w n := by simp [w,inf_sup_left,← inf_assoc]
    refine ⟨w,fun _ => ⟨insert_free ?_,?_⟩⟩
    · intro a ha
      have l : p ≤ splits a s := (iInf_le _ a).trans (iInf_le _ ha)
      have u : pᶜ ≤ splits a t := le_top.trans (ht ⟨a,ha⟩).ge
      exact top_unique (sup_compl_eq_top.symm.le.trans
        (sup_le (transfer_splits l left) (transfer_splits u right)))
    let q := ⨅ a ∈ Cells (insert w F), splits a s
    have qp : q ≤ p := le_iInf fun a => le_iInf fun ha =>
      (iInf_le _ a).trans (iInf_le _ (cells_mono (subset_insert _ _) ha))
    have hit : q ≤ splits w s :=
      (iInf_le _ w).trans (iInf_le _ (self_cell (mem_insert _ _)))
    have same (n) : q ⊓ s n = q ⊓ w n := by
      simpa only [← inf_assoc,inf_eq_left.mpr qp] using congrArg (q ⊓ ·) (left n)
    have bad := transfer_splits hit same
    refine bot_unique ((bad.trans inf_le_right).trans ((iInf_le _ 0).trans ?_))
    exact iSup_le fun n => iSup_le fun _ => inf_compl_eq_bot.le
  exact ⟨s,fun h => (ok h).elim⟩

end Independent

end InfinitaryCombinatorics.Forcing
