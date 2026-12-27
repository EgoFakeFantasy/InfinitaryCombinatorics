import Formalizations.MeetingMADNegative.BooleanKatetovMap
import Formalizations.MeetingMADNegative.BooleanPoison

/-!
# The actual Boolean fixed-source summable ideal operations

The same weighted preimage value is closed under finite union and
subsets, on arbitrary Boolean regions. This verifies the ideal
receiver for the named Katětov map, not just its individual actor
generator tests.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem sourceRowCell_partition {k : ℕ → ℕ} (X : (Σ n, Fin (k n)) → C) :
    PartitionName (sourceRowCell X) := by
  classical
  constructor
  · intro n
    apply top_unique
    by_contra hn
    let d : C := (⨆ B, sourceRowCell X n B)ᶜ
    have hd : d ≠ ⊥ := fun he => hn (compl_eq_bot.mp he).ge
    obtain ⟨q,hq,hnq,B,_,hread⟩ := positive_decide_bits
      (fun i : Fin (k n) => X ⟨n,i⟩) Finset.univ d hd
    have hcell : q ≤ sourceRowCell X n B :=
      le_iInf (fun i => hread i (Finset.mem_univ _))
    exact hnq (bot_unique ((le_inf (hcell.trans (le_iSup _ B)) hq).trans inf_compl_eq_bot.le))
  · intro n B D hne
    have hd : ∃ i, (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
      by_contra! h
      exact hne (Finset.ext (fun i => Iff.intro (h i).1 (h i).2))
    obtain ⟨i,hi⟩ := hd
    have hB : sourceRowCell X n B ≤ if i∈B then X ⟨n,i⟩ else (X ⟨n,i⟩)ᶜ := iInf_le _ i
    have hD : sourceRowCell X n D ≤ if i∈D then X ⟨n,i⟩ else (X ⟨n,i⟩)ᶜ := iInf_le _ i
    apply bot_unique
    apply (inf_le_inf hB hD).trans
    rcases hi with h | h <;> simp [h.1,h.2,inf_comm]

theorem selectedRowCost_union_le {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (n : ℕ)
    (A B D : Finset (Fin (k n))) (h : D⊆A∪B) :
    selectedRowCost v n D ≤ selectedRowCost v n A + selectedRowCost v n B := by
  classical
  unfold selectedRowCost
  have hsub : ∑ i ∈ D, v ⟨n,i⟩ ≤ ∑ i ∈ A∪B, v ⟨n,i⟩ :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => bot_le)
  apply hsub.trans
  have hdecomp := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun i => v ⟨n,i⟩)
  exact (le_add_of_nonneg_right (bot_le : 0≤∑ i ∈ A∩B, v ⟨n,i⟩)).trans_eq hdecomp

/-- Pointwise inclusion in the union of two names on the given region.
The name may be arbitrary in the final Boolean algebra. -/
theorem sourceSummable_union_region {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (X Y Z : (Σ n, Fin (k n)) → C) (d : C)
    (hZ : ∀ s, d ⊓ Z s ≤ X s ⊔ Y s)
    (hX : d ≤ sourceSummableValue v X) (hY : d ≤ sourceSummableValue v Y) :
    d ≤ sourceSummableValue v Z := by
  classical
  by_contra hn
  let d₀ := d ⊓ (sourceSummableValue v Z)ᶜ
  have hd₀ : d₀ ≠ ⊥ := by
    intro he
    have hh : d ≤ ((sourceSummableValue v Z)ᶜ)ᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr he)
    exact hn (by simpa only [compl_compl] using hh)
  have hpX : d₀ ≤ sourceSummableValue v X := inf_le_left.trans hX
  have hpY : d₀ ≤ sourceSummableValue v Y := inf_le_left.trans hY
  let clause (W : (Σ n, Fin (k n)) → C) (K : ℕ) (N : ℕ) : C :=
    ⨆ a : (i : Fin N) → Finset (Fin (k i.val)),
      ⨆ _ : hitAssignmentCost v a ≤ (K : ℝ≥0∞), ⨅ i : Fin N, sourceRowCell W i.val (a i)
  change d₀ ≤ ⨆ K : ℕ, ⨅ N : ℕ, clause X K N at hpX
  change d₀ ≤ ⨆ K : ℕ, ⨅ N : ℕ, clause Y K N at hpY
  obtain ⟨K,hK⟩ := compatible_piece hd₀ hpX
  let d₁ := d₀ ⊓ (⨅ N, clause X K N)
  have hd₁ : d₁ ≠ ⊥ := hK
  obtain ⟨L,hL⟩ := compatible_piece hd₁ (inf_le_left.trans hpY)
  let c := d₁ ⊓ (⨅ N, clause Y L N)
  have hc : c ≠ ⊥ := hL
  have hcX (N : ℕ) : c ≤ clause X K N := inf_le_left.trans (inf_le_right.trans (iInf_le _ N))
  have hcY (N : ℕ) : c ≤ clause Y L N := inf_le_right.trans (iInf_le _ N)
  have hcd : c≤d := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hsum : c ≤ sourceSummableValue v Z := by
    apply le_iSup_of_le (K+L)
    apply le_iInf
    intro N
    change c≤clause Z (K+L) N
    by_contra hN
    let bad := c ⊓ (clause Z (K+L) N)ᶜ
    have hbad : bad≠⊥ := by
      intro h
      have hh : c ≤ ((clause Z (K+L) N)ᶜ)ᶜ :=
        le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h)
      exact hN (by simpa only [compl_compl] using hh)
    have hbadX : bad ≤ clause X K N := inf_le_left.trans (hcX N)
    unfold clause at hbadX
    obtain ⟨A,hA⟩ := compatible_piece hbad hbadX
    obtain ⟨hAcost,hAr⟩ := positive_inf_join hA
    let b₁ := bad ⊓ (⨅ i : Fin N, sourceRowCell X i.val (A i))
    have hb₁ : b₁ ≠ ⊥ := hAr
    have hbY : b₁ ≤ clause Y L N := inf_le_left.trans (inf_le_left.trans (hcY N))
    unfold clause at hbY
    obtain ⟨B,hB⟩ := compatible_piece hb₁ hbY
    obtain ⟨hBcost,hBr⟩ := positive_inf_join hB
    let b₂ := b₁ ⊓ (⨅ i : Fin N, sourceRowCell Y i.val (B i))
    have hb₂ : b₂ ≠ ⊥ := hBr
    obtain ⟨b,hb,hnb,D,hD⟩ := positive_decide_prefix (sourceRowCell Z)
      (sourceRowCell_partition Z) N b₂ hb₂
    have readX (i : Fin N) : b≤sourceRowCell X i.val (A i) :=
      hb.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ i)))
    have readY (i : Fin N) : b≤sourceRowCell Y i.val (B i) :=
      hb.trans (inf_le_right.trans (iInf_le _ i))
    have hbd : b≤d := hb.trans (inf_le_left.trans (inf_le_left.trans
      (inf_le_left.trans hcd)))
    have hsub (i : Fin N) : D i.val⊆A i∪B i := by
      intro x hx
      by_contra hno
      have hnoA : x∉A i := fun h => hno (Finset.mem_union_left _ h)
      have hnoB : x∉B i := fun h => hno (Finset.mem_union_right _ h)
      have hz : b ≤ Z ⟨i.val,x⟩ := by
        have hr := (hD i.val i.isLt).trans (iInf_le _ x)
        simpa [sourceRowCell,hx] using hr
      have hx' : b ≤ (X ⟨i.val,x⟩)ᶜ := by
        have hr := (readX i).trans (iInf_le _ x)
        simpa [sourceRowCell,hnoA] using hr
      have hy' : b ≤ (Y ⟨i.val,x⟩)ᶜ := by
        have hr := (readY i).trans (iInf_le _ x)
        simpa [sourceRowCell,hnoB] using hr
      have hpos := (le_inf hbd hz).trans (hZ ⟨i.val,x⟩)
      have hneg := le_inf hx' hy'
      rw [← compl_sup] at hneg
      exact hnb (bot_unique ((le_inf hpos hneg).trans inf_compl_eq_bot.le))
    have hcost : hitAssignmentCost v (fun i : Fin N => D i.val) ≤ ((K+L : ℕ) : ℝ≥0∞) := by
      calc
        _ ≤ ∑ i : Fin N, (selectedRowCost v i.val (A i)+selectedRowCost v i.val (B i)) :=
          Finset.sum_le_sum (fun i _ => selectedRowCost_union_le v i.val _ _ _ (hsub i))
        _ = hitAssignmentCost v A + hitAssignmentCost v B := Finset.sum_add_distrib
        _ ≤ (K : ℝ≥0∞)+L := add_le_add hAcost hBcost
        _ = _ := by rw [Nat.cast_add]
    have htarget : b≤clause Z (K+L) N :=
      le_iSup_of_le (fun i : Fin N => D i.val) (le_iSup_of_le hcost (le_iInf
        (fun i => hD i.val i.isLt)))
    have hneg : b≤(clause Z (K+L) N)ᶜ :=
      hb.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    exact hnb (bot_unique ((le_inf htarget hneg).trans inf_compl_eq_bot.le))
  have hneg : c ≤ (sourceSummableValue v Z)ᶜ := inf_le_left.trans (inf_le_left.trans inf_le_right)
  exact hc (bot_unique ((le_inf hsum hneg).trans inf_compl_eq_bot.le))

theorem preimageBit_union_region {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (X Y Z : ℕ → C) (d : C) (h : ∀ x, d ⊓ Z x ≤ X x ⊔ Y x)
    (s : Σ n, Fin (k n)) :
    d ⊓ preimageBit p Z s ≤ preimageBit p X s ⊔ preimageBit p Y s := by
  unfold preimageBit
  rw [inf_iSup_eq]
  apply iSup_le
  intro Q
  calc
    _ ≤ p s.1 Q ⊓ (X (packetPoint Q s.2) ⊔ Y (packetPoint Q s.2)) :=
      le_inf (inf_le_right.trans inf_le_left)
        ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (h _))
    _ = (p s.1 Q ⊓ X (packetPoint Q s.2)) ⊔ (p s.1 Q ⊓ Y (packetPoint Q s.2)) :=
      inf_sup_left _ _ _
    _ ≤ _ := sup_le_sup (le_iSup (fun R : Packet => p s.1 R ⊓ X (packetPoint R s.2)) Q) (le_iSup (fun R : Packet => p s.1 R ⊓ Y (packetPoint R s.2)) Q)

theorem tailRowSummable_union_region {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (X Y Z : ℕ → C) (d : C) (h : ∀ x, d ⊓ Z x ≤ X x ⊔ Y x)
    (hX : d ≤ tailRowSummable v p X) (hY : d ≤ tailRowSummable v p Y) :
    d ≤ tailRowSummable v p Z := by
  rw [tailRowSummable_eq_source p hp] at hX hY ⊢
  exact sourceSummable_union_region v _ _ _ d (preimageBit_union_region p X Y Z d h) hX hY

#print axioms sourceSummable_union_region
#print axioms tailRowSummable_union_region
end Formalizations.MeetingMADNegative
