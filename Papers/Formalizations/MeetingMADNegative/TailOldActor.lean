import Formalizations.MeetingMADNegative.BooleanPoison
import Formalizations.MeetingMADNegative.TailRows

/-!
# Old actor equality of the fixed-row and literal-prefix sum readings

The two actual Boolean readings use the same ground actor and literal
generic packet digits. The old actor remains summable through any
complete Boolean map, with no relative localization hypothesis.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

noncomputable def checkReal (B : Type) [CompleteBooleanAlgebra B] (a : Set ℕ) (x : ℕ) : B := by
  classical
  exact if x ∈ a then ⊤ else ⊥

noncomputable def groundRowHits {k : ℕ → ℕ} (a : Set ℕ) (n : ℕ) (Q : Packet) :
    Finset (Fin (k n)) := by
  classical
  exact Finset.univ.filter (fun i => packetPoint Q i ∈ a)

theorem selectedRowCost_check {k : ℕ → ℕ} (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (a : Set ℕ) (n : ℕ) (Q : Packet) :
    selectedRowCost v n (groundRowHits a n Q) = packetRowWeight v a n Q := by
  classical
  simp [selectedRowCost,groundRowHits,packetRowWeight,Finset.sum_filter]

theorem pathWeight_eq_finSum {k : ℕ → ℕ} (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (a : Set ℕ) (n : ℕ) (p : Node) :
    pathWeight v a n p =
      ∑ i : Fin p.length, packetRowWeight v a (n+i.val) p[i.val] := by
  induction p generalizing n with
  | nil => simp [pathWeight]
  | cons Q p ih =>
    simp only [pathWeight,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Nat.add_zero,
      List.getElem_cons_zero]
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ,List.getElem_cons_succ]
    rw [Nat.add_right_comm n 1 i.val,Nat.add_assoc]

theorem rowHitCell_check {U : Ultrafilter ℕ} {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞} (a : Set ℕ) (n : ℕ) (Q : Packet) :
    rowHitCell (k := k) (checkReal (PacketAlgebra U E (fun t => k t.length)
      (fun t => m t.length)) a) n Q (groundRowHits a n Q) = ⊤ := by
  classical
  unfold rowHitCell
  apply iInf_eq_top.mpr
  intro i
  by_cases hi : packetPoint Q i ∈ a <;> simp [checkReal,groundRowHits,hi]

/-- Every old actor has finite preimage weight in the same row-reading
used for arbitrary final names. -/
theorem old_actor_row_forced_summable {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (ha : aᶜ ∈ U) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hf : ∀ x, v x < ∞) :
    rowSummableValue v (checkReal (PacketAlgebra U E (fun t => k t.length)
      (fun t => m t.length)) a) = ⊤ := by
  classical
  let X := checkReal (PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) a
  have hlocal : ∀ T : FixedTree U E k m, ∃ R ≤ T, cone R ≤ rowSummableValue v X := by
    intro T
    obtain ⟨Q,_,hQT,_,havoid⟩ := T.avoid_old_actor a ha
    obtain ⟨t,ht,huniform⟩ := Q.uniform_restriction (ε := 1) (by simp)
    let R := Q.restrictStem t ht
    have hRQ : R.Stronger Q := Q.restrictStem_stronger t ht
    have hhit : ∀ u, Reach R.succ R.stem u → ∀ P ∈ R.succ u,
        (targetHits P a).card ≤ R.minBudget u :=
      fun u hu P hP => havoid u (ht.trans_same hu) P hP
    have hfinite : pathWeight v a 0 R.stem + 1 < ∞ :=
      ENNReal.add_lt_top.mpr ⟨pathWeight_finite v a 0 R.stem hf,ENNReal.one_lt_top⟩
    obtain ⟨B,hB⟩ := ENNReal.exists_nat_mul_gt (a := 1) one_ne_zero hfinite.ne
    have hB' : pathWeight v a 0 R.stem+1 ≤ (B : ℝ≥0∞) := by simpa using hB.le
    refine ⟨R,hRQ.trans hQT,le_iSup_of_le B ?_⟩
    apply le_iInf
    intro N
    apply cone_le_of_dense
    intro P hP
    obtain ⟨P',hPP',hN⟩ := stem_length_dense hu P N
    have hPR : P'.Stronger R := hPP'.trans hP
    obtain ⟨q,hq,hvalid⟩ := hPR.1.path
    have hwpath := FixedTree.actor_path_budget R v a hv hhit Reach.root q hvalid
    have hqbudget : pathCost R.cost R.stem q ≤ 1 := huniform.finite_path hu hvalid
    have hpref : pathWeight v a 0 (P'.stem.take N) ≤ (B : ℝ≥0∞) := by
      calc
        _ ≤ pathWeight v a 0 P'.stem := pathWeight_prefix_le v a 0 (List.take_prefix _ _)
        _ = pathWeight v a 0 R.stem + pathWeight v a R.stem.length q := by
          rw [hq,pathWeight_append,zero_add]
        _ ≤ pathWeight v a 0 R.stem + 1 := add_le_add le_rfl (hwpath.trans hqbudget)
        _ ≤ _ := hB'
    let hit (i : Fin N) : Finset (Fin (k i.val)) :=
      groundRowHits a i.val (stemDigit P' i.val (i.isLt.trans hN))
    have hcost : hitAssignmentCost v hit ≤ (B : ℝ≥0∞) := by
      apply le_trans _ hpref
      rw [pathWeight_eq_finSum]
      have hen : (P'.stem.take N).length=N := by simp [List.length_take,min_eq_left hN.le]
      change (∑ i : Fin N, selectedRowCost v i.val (hit i)) ≤ _
      -- The cast only identifies the same literal finite prefix indices.
      let e : Fin N ≃ Fin (P'.stem.take N).length := finCongr hen.symm
      apply le_trans _ (e.sum_comp (fun j : Fin (P'.stem.take N).length =>
        packetRowWeight v a (0+j.val) (P'.stem.take N)[j.val])).le
      apply Finset.sum_le_sum
      intro i _
      simpa [e,stemDigit,hit] using (selectedRowCost_check v a i.val (stemDigit P' i.val (i.isLt.trans hN))).le
    refine ⟨P',hPP',le_iSup_of_le hit (le_iSup_of_le hcost (le_iInf (fun i => ?_)))⟩
    let Q := stemDigit P' i.val (i.isLt.trans hN)
    apply (genericPacket_decides P' i.val (i.isLt.trans hN)).trans
    apply le_iSup_of_le Q
    rw [show rowHitCell X i.val Q (hit i) = ⊤ from rowHitCell_check a i.val Q,inf_top_eq]
  apply top_unique
  by_contra hn
  have hpos : (rowSummableValue v X)ᶜ ≠ ⊥ :=
    fun he => hn (compl_eq_bot.mp he).ge
  obtain ⟨_,⟨T,rfl⟩,hT⟩ := cone_dense.2 _ hpos
  obtain ⟨R,hRT,hR⟩ := hlocal T
  exact cone_pos R (bot_unique ((le_inf hR ((cone_mono hRT).trans hT)).trans (inf_compl_eq_bot).le))

theorem map_checkReal {B C : Type} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom B C) (a : Set ℕ) (x : ℕ) :
    e (checkReal B a x) = checkReal C a x := by
  classical
  by_cases h : x∈a <;> simp [checkReal,h]

theorem map_rowSummable {U : Ultrafilter ℕ} {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞} {C : Type} [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom (PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) C)
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (X : ℕ → PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) :
    e (rowSummableValue v X) =
      tailRowSummable v (fun n Q => e (genericPacket n Q)) (e ∘ X) := by
  classical
  have hmap (a : Prop) [Decidable a] (b : PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) :
      e (if a then b else bᶜ) = if a then e b else (e b)ᶜ := by
    split_ifs <;> simp
  unfold rowSummableValue tailRowSummable
  simp only [_root_.map_iSup,_root_.map_iInf,rowHitName,tailRowName,
    InfHomClass.map_inf,rowHitCell,tailRowCell,hmap,Function.comp_apply]

/-- Old summability transported by a genuine complete map, with the
same fixed packet map and the literal old actor. -/
theorem old_actor_tail_forced_summable {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞} {C : Type} [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom (PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) C)
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (ha : aᶜ ∈ U) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hf : ∀ x, v x < ∞) :
    tailRowSummable v (fun n Q => e (genericPacket n Q)) (checkReal C a) = ⊤ := by
  let X := checkReal (PacketAlgebra U E (fun t => k t.length) (fun t => m t.length)) a
  have h := congrArg e (old_actor_row_forced_summable hu v a ha hv hf (E := E))
  change e (rowSummableValue v X) = e ⊤ at h
  rw [map_rowSummable,TopHomClass.map_top] at h
  have he : e ∘ X = checkReal C a := funext (map_checkReal e a)
  rwa [he] at h

#print axioms old_actor_row_forced_summable
#print axioms old_actor_tail_forced_summable
end Formalizations.MeetingMADNegative
