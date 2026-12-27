import Formalizations.MeetingMADNegative.BooleanBlocks
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-!
# The actual native Laver property of the packet completion

The earlier bounded partition theorem is strengthened to the native
absolute LaverProperty: arbitrary natural partition names bounded on
an arbitrary nonzero Boolean condition, and a positive growing width
at every coordinate.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

theorem BudgetTree.laver_property {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (wf : ∀ t, w t < ∞) : LaverProperty (PacketAlgebra U E k w) := by
  classical
  intro h hpos hgrow name hn d hd f hbounded
  let B := PacketAlgebra U E k w
  let v (n : ℕ) (a : Fin (f n+1)) : B :=
    (d ⊓ name n a.val) ⊔ if a=0 then dᶜ else ⊥
  have hbase (n : ℕ) : (⨆ a : Fin (f n+1), d ⊓ name n a.val)=d := by
    apply le_antisymm (iSup_le (fun _ => inf_le_left))
    calc
      d = d ⊓ belowAt name n (f n) := (inf_eq_left.mpr (hbounded n)).symm
      _ ≤ _ := by
        unfold belowAt event
        rw [inf_iSup_eq]
        apply iSup_le
        intro a
        rw [inf_iSup_eq]
        apply iSup_le
        intro ha
        exact le_iSup_of_le ⟨a,Nat.lt_succ_of_le ha⟩ le_rfl
  have hp : PartitionName v := by
    constructor
    · intro n
      apply top_unique
      rw [← sup_compl_eq_top (x := d)]
      apply sup_le
      · rw [← hbase n]
        exact iSup_le (fun a => le_iSup_of_le a le_sup_left)
      · exact le_iSup_of_le 0 (by simp [v])
    · intro n a b hne
      have h0 : d ⊓ name n a.val ⊓ (d ⊓ name n b.val)=⊥ := by
        rw [inf_inf_inf_comm,inf_idem,hn.2 n a.val b.val (Fin.val_injective.ne hne),inf_bot_eq]
      by_cases ha : a=0 <;> by_cases hb : b=0
      · exact False.elim (hne (ha.trans hb.symm))
      · subst a
        simp only [v,hb,ite_false,sup_bot_eq,inf_sup_right]
        rw [h0,bot_sup_eq]
        exact bot_unique ((inf_le_inf_left _ inf_le_left).trans compl_inf_eq_bot.le)
      · subst b
        simp only [v,ha,ite_false,sup_bot_eq,inf_sup_left]
        rw [h0,bot_sup_eq]
        exact bot_unique ((inf_le_inf_right _ inf_le_left).trans inf_compl_eq_bot.le)
      · simpa [v,ha,hb] using h0
  have hg : ∀ j, ∃ N, ∀ n ≥ N, j ≤ h n := by
    intro j
    exact eventually_atTop.mp ((tendsto_atTop.mp hgrow) j)
  obtain ⟨_,⟨T,rfl⟩,hT⟩ := cone_dense.2 _ hd
  obtain ⟨S,hST,_,Z,⟨N,hZ⟩,hcap⟩ := T.laver_localize hu hs f v hp wf h hg
  obtain ⟨R,hRS,a,hR⟩ := dense_prefix_decision f v hp N S
  have hdR : cone R ≤ d := (cone_mono (hRS.trans hST)).trans hT
  let Z' (n : ℕ) : Finset ℕ :=
    if n<N then {(a n).val} else (Z n).image Fin.val
  have hwidth (n : ℕ) : (Z' n).card ≤ h n := by
    by_cases hh : n<N
    · simpa [Z',hh] using (Nat.succ_le_of_lt (hpos n))
    · simpa [Z',hh] using (Finset.card_image_le.trans (hZ n (Nat.le_of_not_gt hh)))
  have hread (n : ℕ) (a : Fin (f n+1)) : d ⊓ v n a ≤ name n a.val := by
    by_cases ha : a=0
    · simp [v,ha,inf_sup_left]
    · simp [v,ha]
  refine ⟨cone R,hdR,cone_pos R,⟨Z',hwidth⟩,?_⟩
  intro n
  by_cases hh : n<N
  · have hname : cone R ≤ name n (a n).val := (le_inf hdR (hR n hh)).trans (hread n (a n))
    apply hname.trans
    exact le_iSup_of_le (a n).val (le_iSup_of_le (by simp [Z',hh]) le_rfl)
  · have hc : cone R ≤ event (v n) (fun a => a ∈ Z n) :=
      (cone_mono hRS).trans (hcap n)
    apply (le_inf hdR hc).trans
    unfold event
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    rw [inf_iSup_eq]
    apply iSup_le
    intro hj
    exact le_iSup_of_le j.val (le_iSup_of_le (by
      simp [Z',hh,Finset.mem_image]
      exact ⟨j,hj,rfl⟩) (hread n j))

#print axioms BudgetTree.laver_property
end Formalizations.MeetingMADNegative
