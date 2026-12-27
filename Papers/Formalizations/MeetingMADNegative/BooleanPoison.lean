import Formalizations.MeetingMADNegative.BooleanRows
import Formalizations.MeetingMADNegative.StemBudget
import Formalizations.MeetingMADNegative.BudgetPoisonTree

/-!
# Actual Boolean destruction of a new AD actor's nonsummable preimage

An arbitrary target-real name is first localized on its literal finite
preimage rows by the proved Laver property. The simultaneous rich-tree
poison gives one old actor and a bounded-cost stronger condition.
After deciding a finite bound on intersection with that old actor,
every possible high menu row is excluded. The resulting finite partial
sum bound is forced in the actual regular-open completion.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

theorem shifted_tsum_le (g : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' i, g (n+i)) ≤ ∑' i, g i := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro j
  have hh := sum_le_tsum (f := g) (Finset.range (n+j))
  rw [Finset.sum_range_add] at hh
  exact (le_add_of_nonneg_left bot_le).trans hh

noncomputable def selectedRowCost {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (n : ℕ) (B : Finset (Fin (k n))) : ℝ≥0∞ :=
  ∑ i ∈ B, v ⟨n,i⟩

theorem selectedRowCost_le {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (n : ℕ) (B : Finset (Fin (k n)))
    (m : ℝ≥0∞) (hv : ∀ i, v ⟨n,i⟩ ≤ m) :
    selectedRowCost v n B ≤ B.card * m := by
  unfold selectedRowCost
  calc
    _ ≤ ∑ _i ∈ B, m := Finset.sum_le_sum (fun i _ => hv i)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- The finite source-row sum of any hit set is bounded by the whole
source-row sum. -/
theorem selectedRowCost_all {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (n : ℕ) (B : Finset (Fin (k n))) :
    selectedRowCost v n B ≤ selectedRowCost v n Finset.univ := by
  unfold selectedRowCost
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

theorem early_sum_le (g : ℕ → ℝ≥0∞) (N C : ℕ) :
    (∑ n ∈ Finset.range N, if n<C then g n else 0) ≤
      ∑ n ∈ Finset.range C, g n := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  · exact fun _ _ _ => bot_le

/-- Same forcing, arbitrary target-real name: if it is forced almost
disjoint from all old actors then it is forced to have summable
preimage under the fixed literal packet map. This is an actual
Boolean-completion theorem, not a statement restricted to ground
realizations of the name. -/
theorem new_actor_forced_summable {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (madHit : ∀ H : Set ℕ, UnboundedCarrier H →
      ∃ a ∈ E, UnboundedCarrier (a ∩ H))
    (hEa : ∀ a ∈ E, aᶜ ∈ U)
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (h : ℕ → ℕ) (grows : ∀ d, ∃ N : ℕ, ∀ n ≥ N, d ≤ h n)
    (hWeight : (∑' n, (h n : ℝ≥0∞)*m n) < ∞)
    (X : ℕ → PacketAlgebra U E (fun t => k t.length) (fun t => m t.length))
    (T : FixedTree U E k m) (had : ∀ a ∈ E, cone T ≤ adValue X a) :
    cone T ≤ rowSummableValue v X := by
  classical
  apply cone_le_of_dense
  intro P hP
  have hrowPart := rowHitName_partition hu X
  obtain ⟨S,hSP,_,M,⟨N₁,hM⟩,hLoc⟩ := P.laver_localize_finite hu hs (rowHitName X)
    hrowPart (fun t => hm t.length) h grows
  let width (n : ℕ) := (M n).card
  have hWidthSum : (∑' n, (width n : ℝ≥0∞)*m n) < ∞ := by
    apply tsum_lt_top_of_eventual_bound _ (fun n => (h n : ℝ≥0∞)*m n)
      (fun n => ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hm n)) hWeight N₁
    intro n hn
    have hh : (width n : ℝ≥0∞) ≤ h n := by exact_mod_cast hM n hn
    exact mul_le_mul_of_nonneg_right hh bot_le
  let menu (t : Node) (Q : Packet) : Finset (Finset ℕ) :=
    (M t.length).image (fun B => B.image (packetPoint Q))
  have hwid : ∀ t, Reach S.succ S.stem t → ∀ Q ∈ S.succ t,
      (menu t Q).card ≤ width t.length := by
    intros
    exact Finset.card_image_le
  have hsubMenu : ∀ t, Reach S.succ S.stem t →
      ∀ Q ∈ S.succ t, ∀ B ∈ menu t Q, B ⊆ Q := by
    intro t ht Q hQ B hB x hx
    obtain ⟨B₀,hB₀,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact packetPoint_mem (S.arity t ht Q hQ) i
  have hAdd : ∀ b, IsPacketBranch S.succ S.stem b →
      (∑' n, (width (S.stem++branchPrefix b n).length : ℝ≥0∞)*
        m (S.stem++branchPrefix b n).length) < ∞ := by
    intro b _
    simp only [List.length_append,List.length_ofFn]
    exact (shifted_tsum_le (fun n => (width n : ℝ≥0∞)*m n) S.stem.length).trans_lt hWidthSum
  obtain ⟨a,ha,A,_,hAS,hPoison⟩ := S.poison_refinement hu hs madHit hEa
    (fun t => width t.length) menu hwid hsubMenu hAdd
  obtain ⟨t,ht,huniform⟩ := A.uniform_restriction (ε := 1) (by simp)
  let R := A.restrictStem t ht
  have hRA : R.Stronger A := A.restrictStem_stronger t ht
  have hRT := hRA.trans (hAS.trans (hSP.trans hP))
  have hAD : cone R ≤ adValue X a := (cone_mono hRT).trans (had a ha)
  unfold adValue at hAD
  obtain ⟨P₀,hP₀,N₀,hN₀⟩ := cone_le_iSup_iff.mp hAD R le_rfl
  let C := max R.stem.length N₀
  let fullCost (n : ℕ) := selectedRowCost v n Finset.univ
  let earlyCost := ∑ n ∈ Finset.range C, fullCost n
  have hEarlyFinite : earlyCost < ∞ := by
    apply ENNReal.sum_lt_top.mpr
    intro n hn
    unfold fullCost selectedRowCost
    exact ENNReal.sum_lt_top.mpr (fun i _ => (hv n i).trans_lt (hm n))
  have hBoundFinite : earlyCost + 1 + ∑' n, (width n : ℝ≥0∞)*m n < ∞ :=
    ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hEarlyFinite,ENNReal.one_lt_top⟩,hWidthSum⟩
  obtain ⟨K,hK⟩ := ENNReal.exists_nat_mul_gt (a := 1) one_ne_zero hBoundFinite.ne
  have hK' : earlyCost+1+∑' n, (width n : ℝ≥0∞)*m n ≤ (K : ℝ≥0∞) := by simpa using hK.le
  refine ⟨P₀,hP₀.trans (hRA.trans (hAS.trans hSP)),le_iSup_of_le K ?_⟩
  apply le_iInf
  intro N
  apply cone_le_of_dense
  intro P' hP'
  obtain ⟨Long,hLong,hLen⟩ := stem_length_dense hu P' N
  obtain ⟨F,hFL,B,hReads⟩ := dense_finite_prefix (rowHitName X) hrowPart N Long
  have hF0 := hFL.trans (hLong.trans hP')
  have hFR := hF0.trans hP₀
  have hFA := hFR.trans hRA
  have hFS := hFA.trans hAS
  have hNF : N<F.stem.length := by
    exact hLen.trans_le hFL.1.prefix.length_le
  have hLate (n : ℕ) (hn : n<N) (hnC : C≤n) :
      (B n).card ≤ R.minBudget (F.stem.take n)+width n := by
    have hRle : R.stem.length≤n := (le_max_left _ _).trans hnC
    have hAle : A.stem.length≤n := hRA.1.prefix.length_le.trans hRle
    have hnF : n<F.stem.length := hn.trans hNF
    let u := F.stem.take n
    let Q := stemDigit F n hnF
    have hstep := BudgetTree.stem_step_after hFA n hAle hnF
    have huA : Reach A.succ A.stem u := hstep.1
    have hQA : Q ∈ A.succ u := hstep.2
    have hlen : u.length=n := by
      simp [u,List.length_take,min_eq_left hnF.le]
    have hQsize : Q.card=k n := by
      simpa [hlen] using A.arity u huA Q hQA
    have hPName : cone F ≤ genericPacket n Q := genericPacket_decides F n hnF
    have hBName := hReads n hn
    have hloc : cone F ≤ event (rowHitName X n) (fun B => B∈M n) :=
      (cone_mono hFS).trans (hLoc n)
    have hBn : B n ∈ M n :=
      event_of_compatible hrowPart (by rw [inf_eq_left.mpr hBName]; exact cone_pos F) hloc
    have hMenu : (B n).image (packetPoint Q) ∈ menu u Q := by
      unfold menu
      rw [hlen]
      exact Finset.mem_image.mpr ⟨B n,hBn,rfl⟩
    have hCard : ((B n).image (packetPoint Q)).card = (B n).card :=
      Finset.card_image_of_injective _ (packetPoint_injective hQsize)
    by_contra! hhigh
    have hhigh' : A.minBudget u+width u.length < ((B n).image (packetPoint Q)).card := by
      rw [hCard,hlen]
      exact hhigh
    obtain ⟨x,hx,hxa,hux⟩ := (hPoison u huA).2.2 Q hQA _ hMenu hhigh'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hcell := (le_inf hPName hBName).trans (rowHitName_cell hu X n Q (B n))
    have hXi : cone F ≤ X (packetPoint Q i) := by
      have hh := hcell.trans (iInf_le _ i)
      simpa [rowHitCell,hi] using hh
    have hNle : N₀ ≤ packetPoint Q i := by
      have hnn : N₀≤n := (le_max_right _ _).trans hnC
      rw [hlen] at hux
      exact hnn.trans hux.le
    have hbool : (⨅ x : ℕ, ⨅ _ : N₀ ≤ x ∧ x ∈ a, (X x)ᶜ) ≤
        (X (packetPoint Q i))ᶜ :=
      (iInf_le (fun x : ℕ => ⨅ _ : N₀ ≤ x ∧ x ∈ a, (X x)ᶜ)
        (packetPoint Q i)).trans (iInf_le _ ⟨hNle,hxa⟩)
    have hNotXi : cone F ≤ (X (packetPoint Q i))ᶜ :=
      (cone_mono hF0).trans (hN₀.trans hbool)
    exact cone_pos F (bot_unique ((le_inf hXi hNotXi).trans (inf_compl_eq_bot).le))
  have hRowBound (n : ℕ) (hn : n<N) :
      selectedRowCost v n (B n) ≤
        ((if n<C then fullCost n else 0) +
          (if R.stem.length≤n then R.cost (F.stem.take n) else 0)) +
        (width n : ℝ≥0∞)*m n := by
    by_cases hnc : n<C
    · simp only [hnc,ite_true]
      exact (selectedRowCost_all v n (B n)).trans
        ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
    · have hC : C≤n := Nat.le_of_not_gt hnc
      have hRle : R.stem.length≤n := (le_max_left _ _).trans hC
      have hlen : (F.stem.take n).length=n := by simp [List.length_take,min_eq_left (hn.trans hNF).le]
      have hcard := hLate n hn hC
      have hc : ((B n).card : ℝ≥0∞) ≤
          (R.minBudget (F.stem.take n) : ℝ≥0∞) + width n := by exact_mod_cast hcard
      simp only [hnc,ite_false,zero_add,hRle,ite_true,BudgetTree.cost,hlen]
      rw [← add_mul]
      exact (selectedRowCost_le v n (B n) (m n) (hv n)).trans
        (mul_le_mul_of_nonneg_right hc bot_le)
  have hsum : hitAssignmentCost v (fun i : Fin N => B i.val) ≤ (K : ℝ≥0∞) := by
    change (∑ i : Fin N, selectedRowCost v i.val (B i.val)) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun n => selectedRowCost v n (B n)) N]
    calc
      _ ≤ ∑ n ∈ Finset.range N,
          (((if n<C then fullCost n else 0) +
            (if R.stem.length≤n then R.cost (F.stem.take n) else 0))+
            (width n : ℝ≥0∞)*m n) :=
              Finset.sum_le_sum (fun n hn => hRowBound n (Finset.mem_range.mp hn))
      _ = (∑ n ∈ Finset.range N, if n<C then fullCost n else 0) +
          (∑ n ∈ Finset.range N, if R.stem.length≤n then R.cost (F.stem.take n) else 0) +
          ∑ n ∈ Finset.range N, (width n : ℝ≥0∞)*m n := by
            simp only [Finset.sum_add_distrib]
      _ ≤ earlyCost+1+∑' n, (width n : ℝ≥0∞)*m n :=
        add_le_add (add_le_add (early_sum_le fullCost N C)
          (huniform.stem_partial_charges hu hFR N hNF.le)) (sum_le_tsum _)
      _ ≤ _ := hK'
  refine ⟨F,hFL.trans hLong,?_⟩
  apply le_iSup_of_le (fun i : Fin N => B i.val)
  apply le_iSup_of_le hsum
  exact le_iInf (fun i => hReads i.val i.isLt)

#print axioms new_actor_forced_summable

end Formalizations.MeetingMADNegative

