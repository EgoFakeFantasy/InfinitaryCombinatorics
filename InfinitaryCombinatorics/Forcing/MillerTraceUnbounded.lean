import InfinitaryCombinatorics.Forcing.MillerChildBounds

/-!
# From a destroyed Miller trace to an unbounded real

Keep the original Boolean condition, without assuming the forcing is
ccc or replacing the condition by a nonzero piece. We use tests with
a dummy outcome on the complement of a row union. Infinitely branching
nodes are ruled out by a *different*, finite sampling test.
-/
namespace InfinitaryCombinatorics.Forcing.MadMiller
open Set IdealEscape

variable {B : Type} [CompleteBooleanAlgebra B] {p : B}

theorem stops_bound {w : List ℕ → B} {t : List ℕ} {r : B} {k : ℕ}
    (cut : r ≤ ⨆ a ≤ k, stops w t a) {i : ℕ}
    (hit : r ⊓ occurrence w (i :: t) ≠ ⊥) : i ≤ k := by
  by_contra! gt
  apply hit
  rw [← disjoint_iff,← le_compl_iff_disjoint_right]
  exact cut.trans (iSup_le fun a => iSup_le fun l =>
    iInf_le_of_le i (iInf_le _ (l.trans gt.le)))

theorem bounded_of_successors {w : List ℕ → B} {r : B}
    {b : List ℕ → ℕ}
    (step : ∀ t ∈ boundedNodes b, ∀ i : ℕ, r ⊓ occurrence w (i :: t) ≠ ⊥ → i ≤ b t)
    {s : List ℕ} (hit : r ⊓ occurrence w s ≠ ⊥) : s ∈ boundedNodes b := by
  induction s with
  | nil =>
    intro i t h
    have l := h.length_le
    simp at l
  | cons i t ih =>
    have ht : t ∈ boundedNodes b :=
      ih (fun e => hit (bot_unique ((inf_le_inf_left _ (occurrence_anti _
        (List.suffix_cons i t))).trans_eq e)))
    intro k u l
    rcases List.suffix_or_suffix_of_suffix l (List.suffix_cons i t) with a | a
    · exact ht k u a
    by_cases eq : t.length = (k :: u).length
    · exact ht k u (a.eq_of_length eq ▸ List.suffix_refl _)
    have e : k :: u = i :: t := l.eq_of_length (by
      have m := a.length_le
      have n := l.length_le
      simp only [List.length_cons] at *
      omega)
    cases e
    exact step t ht i hit

/-- The reverse implication of the Miller trace criterion. The name
is chosen from one countable table of ground tests. -/
theorem unbounded_of_destroyed (hd : Destroyed trace p) :
    ∃ v : ℕ → ℕ → B, PartitionName v ∧ ∀ g, p ≤ (leStar v (checkName B g))ᶜ := by
  obtain ⟨w,hw⟩ := hd
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat (List ℕ)
  apply escape_of_no_cutoffs (tasks w j)
  intro q qp pos h cut
  let b (t : List ℕ) := h (true,t)
  obtain ⟨r,rq,rn,M,hM⟩ := bound_children hw hj qp pos cut
  have step (t : List ℕ) (ht : t ∈ boundedNodes b) (i : ℕ)
      (hit : r ⊓ occurrence w (i :: t) ≠ ⊥) : i ≤ b t := by
    have st : r ≤ stops w t (M+1) := by
      refine le_iInf fun k => le_iInf fun l => ?_
      rw [le_compl_iff_disjoint_right,disjoint_iff]
      by_contra ne
      exact Nat.not_succ_le_self _ (l.trans (hM t ht k ne))
    have ct : q ⊓ (⨆ k, stops w t k) ≤ ⨆ k ≤ b t, stops w t k := cut (true,t)
    exact stops_bound ((le_inf rq (st.trans (le_iSup _ (M+1)))).trans ct) hit
  obtain ⟨s,out,hit⟩ := (hw _ (boundedNodes_small b)).1 r (rq.trans qp) rn
  apply out
  apply bounded_of_successors step
  have l : w s ≤ occurrence w s :=
    le_iSup_of_le s (le_iSup (fun _ : s <:+ s => w s) (List.suffix_refl s))
  exact fun e => hit (bot_unique ((inf_le_inf_left r l).trans_eq e))

end InfinitaryCombinatorics.Forcing.MadMiller
