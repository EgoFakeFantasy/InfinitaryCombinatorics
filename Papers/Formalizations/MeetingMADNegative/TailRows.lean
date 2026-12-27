import Formalizations.MeetingMADNegative.BooleanRows

/-!
# Literal row intersections in an arbitrary complete Boolean extension

These names retain the old generic packet via a complete map, but the
target real may be new in the larger completion. No ground reading of
the target membership name is assumed.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

variable {C : Type} [CompleteBooleanAlgebra C]

theorem positive_decide_bits {A : Type} [DecidableEq A] (f : A → C)
    (s : Finset A) (d : C) (hd : d ≠ ⊥) :
    ∃ q ≤ d, q ≠ ⊥ ∧ ∃ B : Finset A, B ⊆ s ∧
      ∀ i ∈ s, q ≤ if i ∈ B then f i else (f i)ᶜ := by
  induction s using Finset.induction_on generalizing d with
  | empty => exact ⟨d,le_rfl,hd,∅,Finset.Subset.refl _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨q,hq,hnq,B,hB,read⟩ := ih d hd
    have haB : a ∉ B := fun h => ha (hB h)
    by_cases hp : q ⊓ f a ≠ ⊥
    · refine ⟨q ⊓ f a,inf_le_left.trans hq,hp,insert a B,
        Finset.insert_subset_insert _ hB,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · have hin : i ≠ a := fun h => ha (h ▸ hi)
        simpa [hin] using (inf_le_left.trans (read i hi))
    · have hp' : q ⊓ (f a)ᶜ ≠ ⊥ := by
        intro hz
        apply hnq
        rw [← sup_inf_inf_compl (x := q) (y := f a),not_ne_iff.mp hp,hz,bot_sup_eq]
      refine ⟨q ⊓ (f a)ᶜ,inf_le_left.trans hq,hp',B,
        hB.trans (Finset.subset_insert _ _),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [haB]
      · exact inf_le_left.trans (read i hi)

noncomputable def tailRowCell {k : ℕ → ℕ} (X : ℕ → C)
    (n : ℕ) (Q : Packet) (B : Finset (Fin (k n))) : C := by
  classical
  exact ⨅ i : Fin (k n), if i ∈ B then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ

noncomputable def tailRowName {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (X : ℕ → C) (n : ℕ) (B : Finset (Fin (k n))) : C :=
  ⨆ Q : Packet, p n Q ⊓ tailRowCell X n Q B

theorem tailRowName_cell {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (X : ℕ → C)
    (n : ℕ) (Q : Packet) (B : Finset (Fin (k n))) :
    p n Q ⊓ tailRowName p X n B ≤ tailRowCell X n Q B := by
  classical
  unfold tailRowName
  rw [inf_iSup_eq]
  apply iSup_le
  intro P
  by_cases h : Q=P
  · subst P
    exact inf_le_right.trans inf_le_right
  · calc
      _ ≤ p n Q ⊓ p n P := inf_le_inf le_rfl inf_le_left
      _ = ⊥ := hp.2 n Q P h
      _ ≤ _ := bot_le

theorem tailRowName_partition {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (X : ℕ → C) : PartitionName (tailRowName (k := k) p X) := by
  classical
  constructor
  · intro n
    apply top_unique
    by_contra hn
    let d : C := (⨆ B, tailRowName (k := k) p X n B)ᶜ
    have hd : d ≠ ⊥ := fun h => hn (compl_eq_bot.mp h).ge
    obtain ⟨Q,hQ⟩ := hp.possible hd n
    obtain ⟨q,hq,hnq,B,_,hB⟩ := positive_decide_bits
      (fun i : Fin (k n) => X (packetPoint Q i)) Finset.univ _ hQ
    have hc : q ≤ tailRowCell X n Q B :=
      le_iInf (fun i => hB i (Finset.mem_univ _))
    have h : q ≤ tailRowName (k := k) p X n B := le_iSup_of_le Q (le_inf (hq.trans inf_le_right) hc)
    have h' : q ≤ ⨆ B, tailRowName (k := k) p X n B :=
      h.trans (le_iSup _ B)
    exact hnq (bot_unique ((le_inf h' (hq.trans inf_le_left)).trans inf_compl_eq_bot.le))
  · intro n B D hne
    apply bot_unique
    unfold tailRowName
    rw [iSup_inf_eq]
    apply iSup_le
    intro Q
    rw [inf_iSup_eq]
    apply iSup_le
    intro P
    by_cases hQP : Q=P
    · subst P
      have hd : ∃ i, (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
        by_contra! h
        apply hne
        ext i
        exact Iff.intro (h i).1 (h i).2
      obtain ⟨i,hi⟩ := hd
      have hB : tailRowCell X n Q B ≤ if i∈B then X (packetPoint Q i)
          else (X (packetPoint Q i))ᶜ := iInf_le _ i
      have hD : tailRowCell X n Q D ≤ if i∈D then X (packetPoint Q i)
          else (X (packetPoint Q i))ᶜ := iInf_le _ i
      calc
        _ ≤ (if i∈B then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ) ⊓
            (if i∈D then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ) :=
              inf_le_inf (inf_le_right.trans hB) (inf_le_right.trans hD)
        _ ≤ ⊥ := by rcases hi with h | h <;> simp [h.1,h.2,inf_comm]
    · calc
        _ ≤ p n Q ⊓ p n P := inf_le_inf inf_le_left inf_le_left
        _ = ⊥ := hp.2 n Q P hQP

noncomputable def tailRowSummable {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (p : ℕ → Packet → C) (X : ℕ → C) : C :=
  ⨆ B : ℕ, ⨅ N : ℕ, ⨆ a : (i : Fin N) → Finset (Fin (k i.val)),
    ⨆ _ : hitAssignmentCost v a ≤ (B : ℝ≥0∞), ⨅ i : Fin N, tailRowName p X i.val (a i)

noncomputable def tailAD (X : ℕ → C) (a : Set ℕ) : C :=
  ⨆ N : ℕ, ⨅ x : ℕ, ⨅ _ : N ≤ x ∧ x ∈ a, (X x)ᶜ

theorem positive_decide_prefix {A : ℕ → Type} [∀ n, Nonempty (A n)]
    (v : ∀ n, A n → C) (hv : PartitionName v)
    (N : ℕ) (d : C) (hd : d ≠ ⊥) :
    ∃ q ≤ d, q ≠ ⊥ ∧ ∃ a : ∀ n, A n, ∀ n < N, q ≤ v n (a n) := by
  classical
  induction N generalizing d with
  | zero => exact ⟨d,le_rfl,hd,fun n => Classical.choice inferInstance,
      fun n hn => False.elim (Nat.not_lt_zero _ hn)⟩
  | succ N ih =>
    obtain ⟨q,hq,hnq,a,ha⟩ := ih d hd
    obtain ⟨x,hx⟩ := hv.possible hnq N
    let a' (n : ℕ) : A n := if h : n=N then h.symm ▸ x else a n
    refine ⟨q ⊓ v N x,inf_le_left.trans hq,hx,a',?_⟩
    intro n hn
    by_cases h : n=N
    · subst n
      simp [a']
    · have hn' : n<N := by omega
      simpa [a',h] using (inf_le_left.trans (ha n hn'))

#print axioms positive_decide_bits
#print axioms tailRowName_partition
#print axioms positive_decide_prefix
end Formalizations.MeetingMADNegative
