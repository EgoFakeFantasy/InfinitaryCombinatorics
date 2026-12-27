import Formalizations.MeetingMADNegative.BooleanMenuPoison
import Formalizations.MeetingMADNegative.TailRows
import Formalizations.MeetingMADNegative.RelativeFiniteLaverInterface
import InfinitaryCombinatorics.Forcing.Projection

/-!
# Permanent poison above an actual complete embedding

An arbitrary final real name is allowed. Relative finite-alphabet Laver
capture supplies a menu name in the intermediate algebra. Actual
successor decisions of this name, and literal one-actor poisoning,
give a dense bounded partial-sum witness in the final algebra.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

theorem projected_tree_condition {U E k m} {C : Type} [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom (PacketAlgebra U E k m) C)
    (d : C) (hd : d ≠ ⊥) (T : BudgetTree U E k m) (hdT : d ≤ e (cone T)) :
    ∃ P ≤ T, ∀ Q ≤ P, d ⊓ e (cone Q) ≠ ⊥ := by
  have hp : project e d ≠ ⊥ := by
    intro h
    apply hd
    have hh := le_map_project e d
    rw [h] at hh
    simp only [BotHomClass.map_bot] at hh
    exact bot_unique hh
  obtain ⟨_,⟨R,rfl⟩,hR⟩ := cone_dense.2 _ hp
  have hRT : cone R ≤ cone T := hR.trans ((project_le e).mpr hdT)
  have hcompat : Compatible R T := cone_compat.mp (by
    rw [inf_eq_left.mpr hRT]
    exact cone_pos R)
  obtain ⟨P,hPR,hPT⟩ := hcompat
  refine ⟨P,hPT,?_⟩
  intro Q hQP hn
  have hQ : cone Q ≤ project e d :=
    (cone_mono (hQP.trans hPR)).trans hR
  have hz : cone Q ⊓ project e d = ⊥ :=
    (project_inf_eq_bot e).mpr (by rwa [inf_comm])
  rw [inf_eq_left.mpr hQ] at hz
  exact cone_pos Q hz

/-- The complete map sends the literal packet partition to the final
algebra. -/
theorem mapped_packet_partition {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E k m} {C : Type} [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom (PacketAlgebra U E k m) C) :
    PartitionName (fun n Q => e (genericPacket n Q)) := by
  constructor
  · intro n
    change (⨆ Q, e (genericPacket n Q)) = ⊤
    rw [← _root_.map_iSup e,(genericPacket_partition hu).1,TopHomClass.map_top]
  · intro n Q R h
    change e (genericPacket n Q) ⊓ e (genericPacket n R) = ⊥
    rw [← InfHomClass.map_inf,(genericPacket_partition hu).2 n Q R h,BotHomClass.map_bot]

theorem stem_child_prefix {U E k w} (T : BudgetTree U E k w)
    (n : ℕ) (hn : n<T.stem.length) :
    child (T.stem.take n) (stemDigit T n hn) <+: T.stem := by
  rw [child,stemDigit,← List.take_succ_eq_append_getElem hn]
  exact List.take_prefix _ _

theorem menu_name_cast {k h : ℕ → ℕ} {B : Type} (V : ∀ n, MenuAt k h n → B)
    {n n' : ℕ} (eq : n=n') (M : MenuAt k h n) :
    V n M = V n' (eq ▸ M) := by
  subst n'
  rfl

theorem poison_cast {k h : ℕ → ℕ} {n n' : ℕ} (eq : n=n')
    (r : ℕ) (M : MenuAt k h n) (Q : Packet) (a : Set ℕ)
    (hit : ∀ B ∈ M.val, r+h n<B.card →
      ∃ i ∈ B, packetPoint Q i ∈ a ∧ n<packetPoint Q i) :
    ∀ B ∈ (eq ▸ M : MenuAt k h n').val, r+h n'<B.card →
      ∃ i ∈ B, packetPoint Q i ∈ a ∧ n'<packetPoint Q i := by
  subst n'
  exact hit

/-- Every final AD real name has finite fixed-source preimage weight,
assuming only the actual relative finite-name Laver property of the
complete embedding above the packet forcing. -/
theorem new_actor_tail_forced_summable {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (madHit : ∀ H : Set ℕ, UnboundedCarrier H →
      ∃ a ∈ E, UnboundedCarrier (a ∩ H))
    (hEa : ∀ a ∈ E, aᶜ ∈ U)
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (h : ℕ → ℕ)
    (hWeight : (∑' n, (h n : ℝ≥0∞)*m n) < ∞)
    {C : Type} [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom (PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) C)
    (hLP : RelativeFiniteLaverAt e h)
    (X : ℕ → C) (T : FixedTree U E k m)
    (d : C) (hdT : d ≤ e (cone T)) (had : ∀ a ∈ E, d ≤ tailAD X a) :
    d ≤ tailRowSummable v (fun n Q => e (genericPacket n Q)) X := by
  classical
  let p : ℕ → Packet → C := fun n Q => e (genericPacket n Q)
  let z := tailRowSummable v p X
  change d ≤ z
  by_contra hn
  have hb : d ⊓ zᶜ ≠ ⊥ := by
    intro h
    exact hn (by simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h))
  have hp : PartitionName p := mapped_packet_partition hu e
  let rows := tailRowName (k := k) p X
  have hrows : PartitionName rows := tailRowName_partition p hp X
  obtain ⟨q,hq,hnq,V,hV,N₁,hLoc⟩ :=
    hLP (fun n => Finset (Fin (k n))) rows hrows (d ⊓ zᶜ) hb
  obtain ⟨P,hPT,hP⟩ := projected_tree_condition e q hnq T
    (hq.trans (inf_le_left.trans hdT))
  obtain ⟨a,ha,S,_,hSP,poison⟩ := P.poison_menu_name hu hs madHit hEa h hm hWeight V hV.1
  obtain ⟨t,ht,huniform⟩ := S.uniform_restriction (ε := 1) (by simp)
  let R := S.restrictStem t ht
  have hRS := S.restrictStem_stronger t ht
  let qR := q ⊓ e (cone R)
  have hnqR : qR ≠ ⊥ := hP R (hRS.trans hSP)
  have hAD : qR ≤ tailAD X a := inf_le_left.trans (hq.trans (inf_le_left.trans (had a ha)))
  unfold tailAD at hAD
  obtain ⟨N₀,hN₀⟩ := compatible_piece hnqR hAD
  let AD := ⨅ x : ℕ, ⨅ _ : N₀ ≤ x ∧ x ∈ a, (X x)ᶜ
  let c := qR ⊓ AD
  have hc : c ≠ ⊥ := hN₀
  have hcR : c ≤ e (cone R) := inf_le_left.trans inf_le_right
  have hcq : c ≤ q := inf_le_left.trans inf_le_left
  let L := max (max R.stem.length N₀) N₁
  let fullCost (n : ℕ) := selectedRowCost v n Finset.univ
  let earlyCost := ∑ n ∈ Finset.range L, fullCost n
  have hEarlyFinite : earlyCost < ∞ := by
    apply ENNReal.sum_lt_top.mpr
    intro n hn
    unfold fullCost selectedRowCost
    exact ENNReal.sum_lt_top.mpr (fun i _ => (hv n i).trans_lt (hm n))
  have hBoundFinite : earlyCost + 1 + ∑' n, (h n : ℝ≥0∞)*m n < ∞ :=
    ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hEarlyFinite,ENNReal.one_lt_top⟩,hWeight⟩
  obtain ⟨K,hK⟩ := ENNReal.exists_nat_mul_gt (a := 1) one_ne_zero hBoundFinite.ne
  have hK' : earlyCost+1+∑' n, (h n : ℝ≥0∞)*m n ≤ (K : ℝ≥0∞) := by simpa using hK.le
  have hsum : c ≤ z := by
    apply le_iSup_of_le K
    apply le_iInf
    intro N
    let target : C := ⨆ a : (i : Fin N) → Finset (Fin (k i.val)),
      ⨆ _ : hitAssignmentCost v a ≤ (K : ℝ≥0∞), ⨅ i : Fin N, rows i.val (a i)
    change c ≤ target
    by_contra hnf
    let bad := c ⊓ targetᶜ
    have hbad : bad ≠ ⊥ := by
      intro hz
      exact hnf (by simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hz))
    obtain ⟨P',hPR,hP'⟩ := projected_tree_condition e bad hbad R (inf_le_left.trans hcR)
    obtain ⟨F,hFP,hLen⟩ := stem_length_dense hu P' N
    let y := bad ⊓ e (cone F)
    have hy : y ≠ ⊥ := hP' F hFP
    obtain ⟨b,hby,hnb,B,hReads⟩ := positive_decide_prefix rows hrows N y hy
    have hbc : b ≤ c := hby.trans (inf_le_left.trans inf_le_left)
    have hbe : b ≤ e (cone F) := hby.trans inf_le_right
    have hFR := hFP.trans hPR
    have hFS := hFR.trans hRS
    have hLate (n : ℕ) (hnN : n<N) (hnL : L≤n) :
        (B n).card ≤ R.minBudget (F.stem.take n)+h n := by
      have hRle : R.stem.length≤n := (le_max_left _ _).trans ((le_max_left _ _).trans hnL)
      have hSle : S.stem.length≤n := hRS.1.prefix.length_le.trans hRle
      have hnF : n<F.stem.length := hnN.trans hLen
      let u := F.stem.take n
      let Q := stemDigit F n hnF
      have hstep := BudgetTree.stem_step_after hFS n hSle hnF
      have huS : Reach S.succ S.stem u := hstep.1
      have hQS : Q ∈ S.succ u := hstep.2
      have hlen : u.length=n := by simp [u,List.length_take,min_eq_left hnF.le]
      obtain ⟨M,hM,hPoison⟩ := poison u huS Q hQS
      let I := S.restrictStem (child u Q) (Reach.next huS hQS)
      have hFI : F.Stronger I := by
        refine ⟨(Reach.next huS hQS).from_prefix hFS.1 (stem_child_prefix F n hnF),?_⟩
        intro x hx
        exact hFS.2 x hx
      have hreadM : b ≤ e (V u.length M) := hbe.trans
        (OrderHomClass.mono e ((cone_mono hFI).trans hM))
      have hreadB := hReads n hnN
      have hn₁ : N₁≤n := (le_max_right _ _).trans hnL
      have hMem : B n ∈ (hlen ▸ M : MenuAt k h n).val := by
        by_contra hnot
        have hx := hLoc n hn₁ (B n) (hlen ▸ M) hnot
        have he : e (V u.length M) = e (V n (hlen ▸ M)) :=
          congrArg e (menu_name_cast V hlen M)
        rw [he] at hreadM
        have hpos : b ≤ rows n (B n) ⊓ e (V n (hlen ▸ M)) := le_inf hreadB hreadM
        have hneg := hbc.trans (hcq.trans hx)
        exact hnb (bot_unique ((le_inf hpos hneg).trans inf_compl_eq_bot.le))
      have hPName : b ≤ p n Q :=
        hbe.trans (OrderHomClass.mono e (genericPacket_decides F n hnF))
      by_contra! hhigh
      have hh : ∃ i ∈ B n, packetPoint Q i ∈ a ∧ n<packetPoint Q i := by
        exact poison_cast hlen (S.minBudget u) M Q a hPoison (B n) hMem hhigh
      obtain ⟨i,hi,hia,hni⟩ := hh
      have hcell := (le_inf hPName hreadB).trans (tailRowName_cell p hp X n Q (B n))
      have hXi : b ≤ X (packetPoint Q i) := by
        have hcell' := hcell.trans (iInf_le _ i)
        simpa [tailRowCell,hi] using hcell'
      have hNle : N₀ ≤ packetPoint Q i :=
        ((le_max_right _ _).trans ((le_max_left _ _).trans hnL)).trans hni.le
      have hbool : AD ≤ (X (packetPoint Q i))ᶜ :=
        (iInf_le (fun x : ℕ => ⨅ _ : N₀ ≤ x ∧ x ∈ a, (X x)ᶜ)
          (packetPoint Q i)).trans (iInf_le _ ⟨hNle,hia⟩)
      have hNotXi := hbc.trans (inf_le_right.trans hbool)
      exact hnb (bot_unique ((le_inf hXi hNotXi).trans inf_compl_eq_bot.le))
    have hRowBound (n : ℕ) (hnN : n<N) :
        selectedRowCost v n (B n) ≤
          ((if n<L then fullCost n else 0) +
            (if R.stem.length≤n then R.cost (F.stem.take n) else 0)) +
          (h n : ℝ≥0∞)*m n := by
      by_cases hnL : n<L
      · simp only [hnL,ite_true]
        exact (selectedRowCost_all v n (B n)).trans
          ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
      · have hL : L≤n := Nat.le_of_not_gt hnL
        have hRle : R.stem.length≤n := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
        have hlen : (F.stem.take n).length=n := by simp [List.length_take,min_eq_left (hnN.trans hLen).le]
        have hcard := hLate n hnN hL
        have hc' : ((B n).card : ℝ≥0∞) ≤
            (R.minBudget (F.stem.take n) : ℝ≥0∞) + h n := by exact_mod_cast hcard
        simp only [hnL,ite_false,zero_add,hRle,ite_true,BudgetTree.cost,hlen]
        rw [← add_mul]
        exact (selectedRowCost_le v n (B n) (m n) (hv n)).trans
          (mul_le_mul_of_nonneg_right hc' bot_le)
    have hCost : hitAssignmentCost v (fun i : Fin N => B i.val) ≤ (K : ℝ≥0∞) := by
      change (∑ i : Fin N, selectedRowCost v i.val (B i.val)) ≤ _
      rw [Fin.sum_univ_eq_sum_range (fun n => selectedRowCost v n (B n)) N]
      calc
        _ ≤ ∑ n ∈ Finset.range N,
            (((if n<L then fullCost n else 0) +
              (if R.stem.length≤n then R.cost (F.stem.take n) else 0))+
              (h n : ℝ≥0∞)*m n) :=
                Finset.sum_le_sum (fun n hn => hRowBound n (Finset.mem_range.mp hn))
        _ = (∑ n ∈ Finset.range N, if n<L then fullCost n else 0) +
            (∑ n ∈ Finset.range N, if R.stem.length≤n then R.cost (F.stem.take n) else 0) +
            ∑ n ∈ Finset.range N, (h n : ℝ≥0∞)*m n := by
              simp only [Finset.sum_add_distrib]
        _ ≤ earlyCost+1+∑' n, (h n : ℝ≥0∞)*m n :=
          add_le_add (add_le_add (early_sum_le fullCost N L)
            (huniform.stem_partial_charges hu hFR N hLen.le)) (sum_le_tsum _)
        _ ≤ _ := hK'
    have ht : b ≤ target :=
      le_iSup_of_le (fun i : Fin N => B i.val) (le_iSup_of_le hCost (le_iInf
        (fun i => hReads i.val i.isLt)))
    have hbneg : b ≤ targetᶜ := hby.trans (inf_le_left.trans inf_le_right)
    exact hnb (bot_unique ((le_inf ht hbneg).trans inf_compl_eq_bot.le))
  have hcz : c ≤ zᶜ := hcq.trans (hq.trans inf_le_right)
  exact hc (bot_unique ((le_inf hsum hcz).trans inf_compl_eq_bot.le))

#print axioms projected_tree_condition
#print axioms new_actor_tail_forced_summable
end Formalizations.MeetingMADNegative
