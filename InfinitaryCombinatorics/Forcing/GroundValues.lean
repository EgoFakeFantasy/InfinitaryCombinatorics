import InfinitaryCombinatorics.Forcing.SplitNames
import InfinitaryCombinatorics.Forcing.TailRelations

/-! Comparisons with the existing ground relational systems. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B]

theorem leStar_ground (x : ℕ → ℕ) {v : ℕ → ℕ → B} (hv : PartitionName v) :
    leStar (checkName B x) v = rowsValue eventualTest v x := by
  refine iSup_congr fun k => iInf_congr fun n => le_antisymm ?_ ?_
  · let p := ⨅ _ : n ≥ k, relationValue (· ≤ ·) (checkName B x n) (v n)
    have total : p ≤ ⨆ a, v n a := le_top.trans (hv.1 n).ge
    calc
      p = p ⊓ (⨆ a, v n a) := (inf_eq_left.mpr total).symm
      _ ≤ _ := by
        rw [inf_iSup_eq]
        refine iSup_le fun a => ?_
        by_cases nz : p ⊓ v n a = ⊥
        · exact nz.le.trans bot_le
        refine le_iSup_of_le a (le_iSup_of_le (show eventualTest k x n a from fun kn => ?_) inf_le_right)
        exact relationValue.decide (v := checkName B x n) (w := v n) (a := x n) (b := a) (R := (· ≤ ·)) nz (by simp [checkName]) inf_le_right
          (inf_le_left.trans (iInf_le _ kn))
  refine le_iInf fun kn => le_iInf fun a => le_iInf fun b => le_iInf fun bad => ?_
  by_cases e : x n = a
  · subst a
    refine le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)
    by_contra nz
    have pos : event (v n) (eventualTest k x n) ⊓ v n b ≠ ⊥ :=
      fun h => nz (bot_unique ((inf_le_inf_left _ inf_le_right).trans_eq h))
    exact bad (event_of_compatible hv pos le_rfl kn)
  simp [checkName,e]

theorem leStar_check [Nontrivial B] (x y : ℕ → ℕ) :
    leStar (checkName B x) (checkName B y) = ⊤ ↔ EventuallyLE x y := by
  rw [leStar_ground x (check_partition y),check_rows,or_iff_left top_ne_bot]
  rfl

noncomputable def checkSubset (B : Type) [CompleteBooleanAlgebra B] (s : Set ℕ) (n : ℕ) : B := by
  classical
  exact if n ∈ s then ⊤ else ⊥

theorem infinite_check [Nontrivial B] {s : Set ℕ} :
    InfiniteName (checkSubset B s) ↔ s.Infinite := by
  constructor
  · intro h
    exact (h.possiblePoints (p := ⊤) top_ne_bot).mono (fun n hn => by
      by_contra out
      exact hn (by simp [checkSubset,out]))
  intro h k
  obtain ⟨n,hn,l⟩ := infinite_tail_point h k
  exact top_unique (le_iSup_of_le n (le_iSup_of_le l (by simp [checkSubset,hn])))

theorem splits_check [Nontrivial B] (x s : Set ℕ) :
    splits (checkSubset B x) (checkSubset B s) = ⊤ ↔ R0.Splits s x := by
  have a : (fun n => checkSubset B x n ⊓ checkSubset B s n) = checkSubset B (x ∩ s) := by
    funext n
    by_cases h : n ∈ x <;> by_cases e : n ∈ s <;> simp [checkSubset,h,e]
  have b : (fun n => checkSubset B x n ⊓ (checkSubset B s n)ᶜ) = checkSubset B (x \ s) := by
    funext n
    by_cases h : n ∈ x <;> by_cases e : n ∈ s <;> simp [checkSubset,h,e]
  rw [splits,a,b,inf_eq_top_iff,infiniteValue_iff,infiniteValue_iff,infinite_check,infinite_check]
  rfl


end InfinitaryCombinatorics.Forcing
