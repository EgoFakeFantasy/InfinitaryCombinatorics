import Formalizations.MeetingMADNegative.TailRows

/-!
# The literal Boolean name of the Katětov witness and its preimage

The source is the entire sigma of the finite source rows. The target
map is the actual increasing packet enumeration at each source row.
The preimage membership name is computed from this partition name, and
its summability value is exactly the fixed-row value used in the poison
theorems.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def packetMapName {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (s : Σ n, Fin (k n)) (x : ℕ) : C :=
  event (p s.1) (fun Q => packetPoint Q s.2=x)

theorem packetMapName_partition {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) : PartitionName (packetMapName (k := k) p) := by
  constructor
  · intro s
    apply top_unique
    rw [← hp.1 s.1]
    apply iSup_le
    intro Q
    exact le_iSup_of_le (packetPoint Q s.2)
      (le_iSup_of_le Q (le_iSup_of_le rfl le_rfl))
  · intro s x y hne
    unfold packetMapName event
    apply bot_unique
    rw [iSup_inf_eq]
    apply iSup_le
    intro Q
    rw [iSup_inf_eq]
    apply iSup_le
    intro hx
    rw [inf_iSup_eq]
    apply iSup_le
    intro R
    rw [inf_iSup_eq]
    apply iSup_le
    intro hy
    by_cases he : Q=R
    · subst R
      exact False.elim (hne (hx.symm.trans hy))
    · exact (hp.2 s.1 Q R he).le

noncomputable def preimageBit {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (X : ℕ → C) (s : Σ n, Fin (k n)) : C :=
  ⨆ Q : Packet, p s.1 Q ⊓ X (packetPoint Q s.2)

/-- Preimage membership means that the actual generic map's value belongs
to the target set name, not an externally chosen row representative. -/
theorem preimageBit_eq_map {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (X : ℕ → C) (s : Σ n, Fin (k n)) :
    preimageBit p X s = ⨆ x : ℕ, packetMapName p s x ⊓ X x := by
  unfold preimageBit packetMapName event
  apply le_antisymm
  · apply iSup_le
    intro Q
    apply le_iSup_of_le (packetPoint Q s.2)
    exact inf_le_inf_right _ (le_iSup_of_le Q (le_iSup_of_le rfl le_rfl))
  · apply iSup_le
    intro x
    rw [iSup_inf_eq]
    apply iSup_le
    intro Q
    rw [iSup_inf_eq]
    apply iSup_le
    intro hQ
    rw [← hQ]
    exact le_iSup (fun R : Packet => p s.1 R ⊓ X (packetPoint R s.2)) Q

theorem preimageBit_on_packet {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (X : ℕ → C) (s : Σ n, Fin (k n)) (Q : Packet) :
    p s.1 Q ⊓ preimageBit p X s = p s.1 Q ⊓ X (packetPoint Q s.2) := by
  unfold preimageBit
  apply le_antisymm
  · rw [inf_iSup_eq]
    apply iSup_le
    intro R
    by_cases h : Q=R
    · subst R
      exact inf_le_right
    · calc
        _ ≤ p s.1 Q ⊓ p s.1 R := inf_le_inf le_rfl inf_le_left
        _ = ⊥ := hp.2 s.1 Q R h
        _ ≤ _ := bot_le
  · exact le_inf inf_le_left (le_iSup (fun R : Packet => p s.1 R ⊓ X (packetPoint R s.2)) Q)

theorem inf_compl_eq_of_inf_eq {d x y : C} (h : d ⊓ x=d ⊓ y) :
    d ⊓ xᶜ=d ⊓ yᶜ := by
  have side {a b : C} (h : d ⊓ a=d ⊓ b) : d ⊓ aᶜ≤d ⊓ bᶜ := by
    apply le_inf inf_le_left
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    rw [inf_right_comm,← h,inf_assoc,inf_compl_eq_bot,inf_bot_eq]
  exact le_antisymm (side h) (side h.symm)

theorem preimageBit_compl_on_packet {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (X : ℕ → C) (s : Σ n, Fin (k n)) (Q : Packet) :
    p s.1 Q ⊓ (preimageBit p X s)ᶜ = p s.1 Q ⊓ (X (packetPoint Q s.2))ᶜ :=
  inf_compl_eq_of_inf_eq (preimageBit_on_packet p hp X s Q)

noncomputable def sourceRowCell {k : ℕ → ℕ} (Y : (Σ n, Fin (k n)) → C)
    (n : ℕ) (B : Finset (Fin (k n))) : C := by
  classical
  exact ⨅ i : Fin (k n), if i∈B then Y ⟨n,i⟩ else (Y ⟨n,i⟩)ᶜ

/-- Exact equality of the physical row and the Boolean preimage row. -/
theorem tailRowName_eq_sourceRowCell {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (X : ℕ → C) (n : ℕ) (B : Finset (Fin (k n))) :
    tailRowName p X n B = sourceRowCell (preimageBit p X) n B := by
  classical
  let Y := preimageBit (k := k) p X
  have read (Q : Packet) (i : Fin (k n)) :
      p n Q ⊓ (if i∈B then Y ⟨n,i⟩ else (Y ⟨n,i⟩)ᶜ) =
        p n Q ⊓ (if i∈B then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ) := by
    by_cases hi : i∈B
    · simp only [hi,ite_true]
      exact preimageBit_on_packet p hp X ⟨n,i⟩ Q
    · simp only [hi,ite_false]
      exact preimageBit_compl_on_packet p hp X ⟨n,i⟩ Q
  apply le_antisymm
  · unfold tailRowName sourceRowCell
    apply iSup_le
    intro Q
    apply le_iInf
    intro i
    have hh : p n Q ⊓ tailRowCell X n Q B ≤
        p n Q ⊓ (if i∈B then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ) :=
      inf_le_inf le_rfl (iInf_le _ i)
    rw [← read Q i] at hh
    exact hh.trans inf_le_right
  · have htop : (⨆ Q, p n Q)=⊤ := hp.1 n
    calc
      sourceRowCell Y n B = (⨆ Q, p n Q) ⊓ sourceRowCell Y n B := by rw [htop,top_inf_eq]
      _ ≤ _ := by
        rw [iSup_inf_eq]
        apply iSup_le
        intro Q
        apply le_iSup_of_le Q
        refine le_inf inf_le_left ?_
        unfold tailRowCell
        apply le_iInf
        intro i
        have hh : p n Q ⊓ sourceRowCell Y n B ≤
            p n Q ⊓ (if i∈B then Y ⟨n,i⟩ else (Y ⟨n,i⟩)ᶜ) :=
          inf_le_inf le_rfl (iInf_le _ i)
        rw [read Q i] at hh
        exact hh.trans inf_le_right

noncomputable def sourceSummableValue {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (Y : (Σ n, Fin (k n)) → C) : C :=
  ⨆ B : ℕ, ⨅ N : ℕ, ⨆ a : (i : Fin N) → Finset (Fin (k i.val)),
    ⨆ _ : hitAssignmentCost v a ≤ (B : ℝ≥0∞), ⨅ i : Fin N, sourceRowCell Y i.val (a i)

theorem tailRowSummable_eq_source {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (X : ℕ → C) (v : (Σ n, Fin (k n)) → ℝ≥0∞) :
    tailRowSummable v p X = sourceSummableValue v (preimageBit p X) := by
  unfold tailRowSummable sourceSummableValue
  simp only [tailRowName_eq_sourceRowCell p hp]

#print axioms packetMapName_partition
#print axioms tailRowName_eq_sourceRowCell
#print axioms tailRowSummable_eq_source
end Formalizations.MeetingMADNegative
