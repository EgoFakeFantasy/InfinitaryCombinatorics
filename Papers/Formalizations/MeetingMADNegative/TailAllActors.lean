import Formalizations.MeetingMADNegative.TailPoison
import Formalizations.MeetingMADNegative.TailOldActor

/-!
# Every member of the final AD family

For an arbitrary final actor name, equality with an old actor and
almost disjointness from all old actors are the exhaustive Boolean
cases. Old-budget transfer and permanent poison handle both.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def equalOld (X : ℕ → C) (a : Set ℕ) : C := by
  classical
  exact ⨅ x : ℕ, if x ∈ a then X x else (X x)ᶜ

theorem equalOld_rowCell {k : ℕ → ℕ}
    (X : ℕ → C) (a : Set ℕ) (d : C) (hd : d ≤ equalOld X a)
    (n : ℕ) (Q : Packet) (B : Finset (Fin (k n))) :
    d ⊓ tailRowCell (checkReal C a) n Q B ≤ tailRowCell X n Q B := by
  classical
  unfold tailRowCell
  apply le_iInf
  intro i
  have he : d ≤ if packetPoint Q i ∈ a then X (packetPoint Q i) else (X (packetPoint Q i))ᶜ :=
    hd.trans (iInf_le _ (packetPoint Q i))
  have hcheck : d ⊓ (⨅ j : Fin (k n), if j ∈ B then checkReal C a (packetPoint Q j)
      else (checkReal C a (packetPoint Q j))ᶜ) ≤
      if i∈B then checkReal C a (packetPoint Q i) else (checkReal C a (packetPoint Q i))ᶜ :=
    inf_le_right.trans (iInf_le _ i)
  by_cases hB : i∈B <;> by_cases ha : packetPoint Q i ∈ a
  · exact le_trans inf_le_left (by simpa [hB,ha] using he)
  · exact (by simpa [hB,ha,checkReal] using hcheck : _ ≤ (⊥ : C)).trans bot_le
  · exact (by simpa [hB,ha,checkReal] using hcheck : _ ≤ (⊥ : C)).trans bot_le
  · exact le_trans inf_le_left (by simpa [hB,ha] using he)

theorem equalOld_rowName {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (X : ℕ → C) (a : Set ℕ) (d : C) (hd : d ≤ equalOld X a)
    (n : ℕ) (B : Finset (Fin (k n))) :
    d ⊓ tailRowName p (checkReal C a) n B ≤ tailRowName p X n B := by
  unfold tailRowName
  rw [inf_iSup_eq]
  apply iSup_le
  intro Q
  apply le_iSup_of_le Q
  refine le_inf (inf_le_right.trans inf_le_left) ?_
  exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
    (equalOld_rowCell X a d hd n Q B)

theorem equalOld_sum_le {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (X : ℕ → C) (a : Set ℕ) (d : C) (hd : d ≤ equalOld X a) :
    d ⊓ tailRowSummable v p (checkReal C a) ≤ tailRowSummable v p X := by
  unfold tailRowSummable
  rw [inf_iSup_eq]
  apply iSup_le
  intro K
  apply le_iSup_of_le K
  apply le_iInf
  intro N
  apply (inf_le_inf_left _ (iInf_le _ N)).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro B
  apply le_iSup_of_le B
  rw [inf_iSup_eq]
  apply iSup_le
  intro hB
  apply le_iSup_of_le hB
  apply le_iInf
  intro i
  exact (le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans
    (equalOld_rowName p X a d hd i.val (B i))

/-- Actual final actor membership region: for every old actor the name
is either equal to it or almost disjoint. No ground actor choice is
assumed, and the old-actor equality region may be an uncountable join. -/
theorem final_actor_forced_summable {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (madHit : ∀ H : Set ℕ, UnboundedCarrier H →
      ∃ a ∈ E, UnboundedCarrier (a ∩ H))
    (hEa : ∀ a ∈ E, aᶜ ∈ U)
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (h : ℕ → ℕ)
    (hWeight : (∑' n, (h n : ℝ≥0∞)*m n) < ∞)
    (e : CompleteLatticeHom (PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) C)
    (hLP : RelativeFiniteLaverAt e h)
    (X : ℕ → C) (T : FixedTree U E k m)
    (d : C) (hdT : d ≤ e (cone T))
    (actor : ∀ a ∈ E, d ≤ equalOld X a ⊔ tailAD X a) :
    d ≤ tailRowSummable v (fun n Q => e (genericPacket n Q)) X := by
  classical
  let p : ℕ → Packet → C := fun n Q => e (genericPacket n Q)
  let z := tailRowSummable v p X
  let old := ⨆ a : Set ℕ, ⨆ _ : a∈E, equalOld X a
  have hOld : d ⊓ old ≤ z := by
    unfold old
    rw [inf_iSup_eq]
    apply iSup_le
    intro a
    rw [inf_iSup_eq]
    apply iSup_le
    intro ha
    have hsOld := old_actor_tail_forced_summable hu e v a (hEa a ha) hv
      (fun x => (hv x.1 x.2).trans_lt (hm x.1))
    have hh := equalOld_sum_le p v X a (d ⊓ equalOld X a) inf_le_right
    change (d ⊓ equalOld X a) ⊓ tailRowSummable v (fun n Q => e (genericPacket n Q))
      (checkReal C a) ≤ z at hh
    rwa [hsOld,inf_top_eq] at hh
  have had : ∀ a ∈ E, d ⊓ oldᶜ ≤ tailAD X a := by
    intro a ha
    have hsub : equalOld X a ≤ old := le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    calc
      d ⊓ oldᶜ ≤ (equalOld X a ⊔ tailAD X a) ⊓ oldᶜ :=
        inf_le_inf (actor a ha) le_rfl
      _ = (equalOld X a ⊓ oldᶜ) ⊔ (tailAD X a ⊓ oldᶜ) := inf_sup_right _ _ _
      _ ≤ tailAD X a := by
        have hz : equalOld X a ⊓ oldᶜ = ⊥ := bot_unique
          ((inf_le_inf_right _ hsub).trans inf_compl_eq_bot.le)
        rw [hz,bot_sup_eq]
        exact inf_le_left
  have hNew := new_actor_tail_forced_summable hu hs madHit hEa v hm hv h hWeight e hLP X T
    (d ⊓ oldᶜ) (inf_le_left.trans hdT) had
  change d ≤ z
  rw [← sup_inf_inf_compl (x := d) (y := old)]
  exact sup_le hOld hNew

#print axioms equalOld_sum_le
#print axioms final_actor_forced_summable
end Formalizations.MeetingMADNegative
