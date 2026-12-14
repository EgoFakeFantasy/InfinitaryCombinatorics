import InfinitaryCombinatorics.Forcing.GroundValues
import InfinitaryCombinatorics.MAD.Ideal

/-! Boolean tests for positivity modulo the ideal of a ground family.
Finite unions and finite errors are handled below an arbitrary Boolean
condition. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → B}
  {A : Set (Set ℕ)} {s t : Set ℕ}

noncomputable def meetValue (v : ℕ → B) (s : Set ℕ) :=
  infiniteValue (v ⊓ checkSubset B s)

theorem finiteOn_eq (v : ℕ → B) (s : Set ℕ) : finiteOn v s = (meetValue v s)ᶜ := by
  unfold finiteOn meetValue infiniteValue
  rw [compl_iInf]
  refine iSup_congr fun k => ?_
  rw [compl_iSup]
  refine iInf_congr fun n => ?_
  rw [compl_iSup]
  refine iInf_congr fun _ => ?_
  by_cases hn : n ∈ s <;> simp [checkSubset,hn]

theorem meetValue_mono (sub : s ⊆ t) : meetValue v s ≤ meetValue v t := by
  apply infiniteValue_mono
  intro n
  by_cases hn : n ∈ s
  · simp [checkSubset,hn,sub hn]
  simp [checkSubset,hn]

theorem meetValue_union (v : ℕ → B) (s t : Set ℕ) :
    meetValue v (s ∪ t) = meetValue v s ⊔ meetValue v t := by
  unfold meetValue
  rw [← infiniteValue_union]
  congr 1
  funext n
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp [checkSubset,hs,ht]

theorem meetValue_finite (fin : s.Finite) : meetValue v s = ⊥ := by
  obtain ⟨k,hk⟩ := fin.bddAbove
  refine bot_unique (iInf_le_of_le (k+1) (iSup_le fun n => iSup_le fun hn => ?_))
  have out : n ∉ s := fun mem => Nat.not_succ_le_self _ (hn.trans (hk mem))
  simp [checkSubset,out]

theorem finiteOn_ideal (small : InIdeal A s) (fin : ∀ a ∈ A, p ≤ finiteOn v a) :
    p ≤ finiteOn v s := by
  obtain ⟨F,hF,sub,almost⟩ := small
  revert almost
  have all : p ≤ (meetValue v (⋃ a ∈ F, a))ᶜ := by
    induction F,hF using Set.Finite.induction_on with
    | empty => simp [meetValue_finite (v := v) finite_empty]
    | @insert a F _ _ ih =>
      rw [biUnion_insert,meetValue_union,compl_sup]
      exact le_inf ((fin a (sub (mem_insert _ _))).trans_eq (finiteOn_eq v a))
        (ih (fun _ h => sub (mem_insert_of_mem _ h)))
  intro almost
  have le : meetValue v s ≤ meetValue v (⋃ a ∈ F, a) := by
    have u : s ⊆ (s \ ⋃ a ∈ F, a) ∪ (⋃ a ∈ F, a) :=
      fun _ h => or_iff_not_imp_right.mpr (fun out => ⟨h,out⟩)
    refine (meetValue_mono u).trans ?_
    rw [meetValue_union,meetValue_finite almost,bot_sup_eq]
  exact all.trans ((compl_le_compl le).trans_eq (finiteOn_eq v s).symm)

/-- Positive even after deleting an arbitrary member of the ground ideal. -/
def PositiveBelow (A : Set (Set ℕ)) (p : B) (v : ℕ → B) :=
  ∀ s, InIdeal A s → p ≤ meetValue v sᶜ

theorem InfiniteName.positive_of_orthogonal (hv : InfiniteName v)
    (miss : ∀ a ∈ A, p ≤ finiteOn v a) : PositiveBelow A p v := by
  intro s hs
  have le := finiteOn_ideal hs miss
  rw [finiteOn_eq] at le
  have e : meetValue v s ⊔ meetValue v sᶜ = ⊤ := by
    rw [← meetValue_union,union_compl_self]
    have top : checkSubset B univ = ⊤ := by funext n; simp [checkSubset]
    rw [meetValue,top,inf_top_eq,infiniteValue_iff]
    exact hv
  exact le.trans (by rw [← inf_top_eq (meetValue v s)ᶜ,← e,inf_sup_left,
    compl_inf_eq_bot,bot_sup_eq]; exact inf_le_right)

theorem PositiveBelow.possible (hv : PositiveBelow A p v) {q : B}
    (hq : q ≠ ⊥) (l : q ≤ p) : ¬ InIdeal A (possiblePoints v q) := by
  intro small
  obtain ⟨n,pos⟩ := compatible_piece hq ((l.trans (hv _ small)).trans (iInf_le _ 0))
  rw [inf_iSup_eq] at pos
  obtain ⟨_,hit⟩ := positive_join pos
  have mem : n ∈ possiblePoints v q :=
    fun e => hit (bot_unique ((inf_le_inf_left q inf_le_left).trans_eq e))
  exact hit (by simp [checkSubset,mem])


end InfinitaryCombinatorics.Forcing
