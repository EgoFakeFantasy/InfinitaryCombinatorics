import Formalizations.MeetingMADNegative.BooleanOldBudget
import Formalizations.MeetingMADNegative.BooleanBlocks

/-!
# Arbitrary target-real Boolean names and their literal preimage rows

The row name is read from the actual generic packet and the Boolean
membership values of an arbitrary target subset of the naturals.
The result is a genuine partition name over all finite subsets of
the fixed source row.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

/-- Finite prefix decisions for arbitrary coordinate types, not only
bounded natural codes. -/
theorem dense_finite_prefix {U E k w} {A : ℕ → Type}
    [∀ n, Nonempty (A n)]
    (v : ∀ n, A n → PacketAlgebra U E k w) (hv : PartitionName v)
    (N : ℕ) (P : BudgetTree U E k w) :
    ∃ Q ≤ P, ∃ a : ∀ n, A n, ∀ n < N, cone Q ≤ v n (a n) := by
  classical
  induction N generalizing P with
  | zero => exact ⟨P,le_rfl,fun n => Classical.choice inferInstance,
      fun n hn => False.elim (Nat.not_lt_zero _ hn)⟩
  | succ N ih =>
      obtain ⟨R,hRP,a,ha⟩ := ih P
      have hjoin : cone R ≤ ⨆ x, v N x := by rw [hv.1]; exact le_top
      obtain ⟨Q,hQR,x,hx⟩ := cone_le_iSup_iff.mp hjoin R le_rfl
      let a' (n : ℕ) : A n := if h : n=N then h.symm ▸ x else a n
      refine ⟨Q,hQR.trans hRP,a',?_⟩
      intro n hn
      by_cases h : n=N
      · subst n
        simpa [a'] using hx
      · have hn' : n<N := by omega
        simpa [a',h] using (cone_mono hQR).trans (ha n hn')

/-- Actual arbitrary finite-alphabet Laver localization via a concrete
enumeration of each finite coordinate type. -/
theorem BudgetTree.laver_localize_finite {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) {A : ℕ → Type}
    [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (v : ∀ n, A n → PacketAlgebra U E k w) (hv : PartitionName v)
    (wf : ∀ t, w t < ∞)
    (h : ℕ → ℕ) (grows : ∀ d, ∃ N : ℕ, ∀ n ≥ N, d ≤ h n) :
    ∃ S ≤ T, S.stem=T.stem ∧ ∃ Z : ∀ n, Finset (A n),
      (∃ N : ℕ, ∀ n ≥ N, (Z n).card ≤ h n) ∧
      ∀ n, cone S ≤ event (v n) (fun a => a ∈ Z n) := by
  classical
  let B (n : ℕ) := Fintype.card (A n)-1
  let e (n : ℕ) : A n ≃ Fin (B n+1) := (Fintype.equivFin (A n)).trans
    (finCongr (by have h := Fintype.card_pos (α := A n); dsimp [B]; omega))
  let v' (n : ℕ) (a : Fin (B n+1)) := v n ((e n).symm a)
  have hv' : PartitionName v' := by
    constructor
    · intro j
      apply top_unique
      rw [← hv.1 j]
      apply iSup_le
      intro a
      exact le_iSup_of_le (e j a) (by simp [v'])
    · intro j a a' hne
      exact hv.2 _ _ _ ((e j).symm.injective.ne hne)
  obtain ⟨S,hS,hs',Z,hwidth,hlocal⟩ := T.laver_localize hu hs B v' hv' wf h grows
  let M (n : ℕ) := (Z n).image (e n).symm
  refine ⟨S,hS,hs',M,?_,?_⟩
  · obtain ⟨N,hN⟩ := hwidth
    exact ⟨N,fun n hn => Finset.card_image_le.trans (hN n hn)⟩
  · intro n
    apply (hlocal n).trans
    unfold event
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    exact le_iSup_of_le ((e n).symm a)
      (le_iSup_of_le (Finset.mem_image.mpr ⟨a,ha,rfl⟩) le_rfl)

noncomputable def booleanBit {U E k m} (X : ℕ → PacketAlgebra U E k m)
    (n : ℕ) (b : Bool) : PacketAlgebra U E k m :=
  if b then X n else (X n)ᶜ

theorem booleanBit_partition {U E k m} (X : ℕ → PacketAlgebra U E k m) :
    PartitionName (booleanBit X) := by
  constructor
  · intro n
    apply top_unique
    have he : X n ⊔ (X n)ᶜ = ⊤ := sup_compl_eq_top
    rw [← he]
    exact sup_le (le_iSup_of_le true (by simp [booleanBit]))
      (le_iSup_of_le false (by simp [booleanBit]))
  · intro n a b hne
    cases a <;> cases b <;> simp_all [booleanBit,inf_comm]

noncomputable def rowHitCell {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (X : ℕ → PacketAlgebra U E (fun t => k t.length) (fun t => m t.length))
    (n : ℕ) (Q : Packet) (B : Finset (Fin (k n))) :
    PacketAlgebra U E (fun t => k t.length) (fun t => m t.length) := by
  classical
  exact ⨅ i : Fin (k n), if i ∈ B then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ

noncomputable def rowHitName {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (X : ℕ → PacketAlgebra U E (fun t => k t.length) (fun t => m t.length))
    (n : ℕ) (B : Finset (Fin (k n))) :
    PacketAlgebra U E (fun t => k t.length) (fun t => m t.length) :=
  ⨆ Q : Packet, genericPacket n Q ⊓ rowHitCell X n Q B

/-- Exact row cell read on a literal decided generic packet. -/
theorem rowHitName_cell {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (X : ℕ → PacketAlgebra U E (fun t => k t.length) (fun t => m t.length))
    (n : ℕ) (Q : Packet) (B : Finset (Fin (k n))) :
    genericPacket n Q ⊓ rowHitName X n B ≤ rowHitCell X n Q B := by
  classical
  unfold rowHitName
  rw [inf_iSup_eq]
  apply iSup_le
  intro P
  by_cases h : Q=P
  · subst P
    exact inf_le_right.trans inf_le_right
  · calc
      _ ≤ genericPacket n Q ⊓ genericPacket n P := inf_le_inf le_rfl inf_le_left
      _ = ⊥ := (genericPacket_partition hu).2 n Q P h
      _ ≤ _ := bot_le

/-- The actual row intersection of an arbitrary target subset name with
the generic packet is a genuine finite-alphabet partition name. -/
theorem rowHitName_partition {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (X : ℕ → PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) :
    PartitionName (rowHitName X) := by
  classical
  constructor
  · intro n
    have hcone : ∀ T : FixedTree U E k m, cone T ≤ ⨆ B, rowHitName X n B := by
      intro T
      apply cone_le_iSup_iff.mpr
      intro P hPT
      obtain ⟨R,hRP,hn⟩ := stem_length_dense hu P n
      let Q := stemDigit R n hn
      let point (j : ℕ) := if hj : j < k n then packetPoint Q ⟨j,hj⟩ else 0
      let bits := booleanBit (X ∘ point)
      have hbits := booleanBit_partition (X ∘ point)
      obtain ⟨S,hSR,a,ha⟩ := dense_finite_prefix bits hbits (k n) R
      let B : Finset (Fin (k n)) := Finset.univ.filter (fun i => a i.val)
      have hcell : cone S ≤ rowHitCell X n Q B := by
        unfold rowHitCell
        apply le_iInf
        intro i
        have hh := ha i.val i.isLt
        have hpoint : point i.val = packetPoint Q i := by
          unfold point
          rw [dite_eq_left i.isLt]
        by_cases hb : i ∈ B
        · have he : a i.val = true := (Finset.mem_filter.mp hb).2
          simpa [bits,booleanBit,hpoint,he,hb] using hh
        · have he : a i.val = false := Bool.eq_false_of_not_eq_true
            (fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
          simpa [bits,booleanBit,hpoint,he,hb] using hh
      have hpacket : cone S ≤ genericPacket n Q :=
        (cone_mono hSR).trans (genericPacket_decides R n hn)
      exact ⟨S,hSR.trans hRP,B,le_iSup_of_le Q (le_inf hpacket hcell)⟩
    apply top_unique
    by_contra hn
    have hpos : (⨆ B, rowHitName X n B)ᶜ ≠ ⊥ :=
      fun h => hn (compl_eq_bot.mp h).ge
    obtain ⟨_,⟨T,rfl⟩,hT⟩ := cone_dense.2 _ hpos
    exact cone_pos T (bot_unique ((le_inf (hcone T) hT).trans (inf_compl_eq_bot).le))
  · intro n B C hne
    apply bot_unique
    unfold rowHitName
    rw [iSup_inf_eq]
    apply iSup_le
    intro Q
    rw [inf_iSup_eq]
    apply iSup_le
    intro P
    by_cases hQP : Q=P
    · subst P
      have hd : ∃ i, (i ∈ B ∧ i ∉ C) ∨ (i ∈ C ∧ i ∉ B) := by
        by_contra! h
        apply hne
        ext i
        exact Iff.intro (h i).1 (h i).2
      obtain ⟨i,hi⟩ := hd
      have hB : rowHitCell X n Q B ≤ if i∈B then X (packetPoint Q i)
          else (X (packetPoint Q i))ᶜ := iInf_le _ i
      have hC : rowHitCell X n Q C ≤ if i∈C then X (packetPoint Q i)
          else (X (packetPoint Q i))ᶜ := iInf_le _ i
      calc
        _ ≤ (if i∈B then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ) ⊓
            (if i∈C then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ) :=
              inf_le_inf (inf_le_right.trans hB) (inf_le_right.trans hC)
        _ ≤ ⊥ := by rcases hi with h | h <;> simp [h.1,h.2,inf_comm]
    · calc
        _ ≤ genericPacket n Q ⊓ genericPacket n P := inf_le_inf inf_le_left inf_le_left
        _ = ⊥ := (genericPacket_partition hu).2 n Q P hQP

/-- The finite sum on an assignment of hit sets to the first N rows. -/
noncomputable def hitAssignmentCost {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) {N : ℕ}
    (a : (i : Fin N) → Finset (Fin (k i.val))) : ℝ≥0∞ :=
  ∑ i : Fin N, ∑ x ∈ a i, v ⟨i.val,x⟩

/-- The actual Boolean value of bounded partial sums of the preimage
weights (equivalently finite total nonnegative weight). -/
noncomputable def rowSummableValue {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (X : ℕ → PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) :
    PacketAlgebra U E (fun t => k t.length) (fun t => m t.length) :=
  ⨆ B : ℕ, ⨅ N : ℕ, ⨆ a : (i : Fin N) → Finset (Fin (k i.val)),
    ⨆ _ : hitAssignmentCost v a ≤ (B : ℝ≥0∞), ⨅ i : Fin N, rowHitName X i.val (a i)

/-- Boolean value that the target real meets the old actor only at
finitely many physical points. -/
noncomputable def adValue {U E k w}
    (X : ℕ → PacketAlgebra U E k w) (a : Set ℕ) : PacketAlgebra U E k w :=
  ⨆ N : ℕ, ⨅ x : ℕ, ⨅ _ : N ≤ x ∧ x ∈ a, (X x)ᶜ

#print axioms BudgetTree.laver_localize_finite
#print axioms rowHitName_partition

end Formalizations.MeetingMADNegative

