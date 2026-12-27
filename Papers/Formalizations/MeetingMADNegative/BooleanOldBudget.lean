import Formalizations.MeetingMADNegative.BooleanPacket
import Formalizations.MeetingMADNegative.OldActorBudget
import Formalizations.MeetingMADNegative.FixedWeightRows

/-!
# Literal generic packet coordinates and actual Boolean old-actor budget

The old actor's weighted preimage summability is forced in the actual
regular-open completion. The proof uses a deeper uniform-budget stem
and bounds *all* finite generic prefixes, without assuming analytic
absoluteness of branchwise convergence.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

abbrev FixedTree (U : Ultrafilter ℕ) (E : Set (Set ℕ))
    (k : ℕ → ℕ) (m : ℕ → ℝ≥0∞) :=
  BudgetTree U E (fun t => k t.length) (fun t => m t.length)

noncomputable def packetPoint (Q : Packet) {k : ℕ} (i : Fin k) : ℕ := by
  classical
  exact if h : Q.card=k then (Q.equivFin.symm (Fin.cast h.symm i)).val else 0

theorem packetPoint_mem {Q : Packet} {k : ℕ} (h : Q.card=k) (i : Fin k) :
    packetPoint Q i ∈ Q := by
  unfold packetPoint
  rw [dite_eq_left h]
  exact (Q.equivFin.symm (Fin.cast h.symm i)).property

theorem packetPoint_injective {Q : Packet} {k : ℕ} (h : Q.card=k) :
    Function.Injective (packetPoint Q : Fin k → ℕ) := by
  intro i j hij
  unfold packetPoint at hij
  rw [dite_eq_left h,dite_eq_left h] at hij
  exact Fin.cast_injective _ (Q.equivFin.symm.injective (Subtype.ext hij))

theorem packetPoint_surj {Q : Packet} {k : ℕ} (h : Q.card=k) :
    ∀ x ∈ Q, ∃ i : Fin k, packetPoint Q i=x := by
  intro x hx
  refine ⟨Fin.cast h (Q.equivFin ⟨x,hx⟩),?_⟩
  unfold packetPoint
  rw [dite_eq_left h]
  simp

noncomputable def packetRowWeight {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ) (n : ℕ) (Q : Packet) : ℝ≥0∞ := by
  classical
  exact ∑ i : Fin (k n), if packetPoint Q i ∈ a then v ⟨n,i⟩ else 0

theorem packetRowWeight_le {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (n : ℕ) (Q : Packet) (hQ : Q.card=k n) (m : ℝ≥0∞)
    (hv : ∀ i, v ⟨n,i⟩ ≤ m) :
    packetRowWeight v a n Q ≤ (targetHits Q a).card * m := by
  classical
  let hit := Finset.univ.filter (fun i : Fin (k n) => packetPoint Q i ∈ a)
  have hh : hit.image (packetPoint Q) ⊆ targetHits Q a := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨packetPoint_mem hQ i,(Finset.mem_filter.mp hi).2⟩
  have hc : hit.card ≤ (targetHits Q a).card := by
    rw [← Finset.card_image_of_injective _ (packetPoint_injective hQ)]
    exact Finset.card_le_card hh
  unfold packetRowWeight
  rw [← Finset.sum_filter]
  change (∑ i ∈ hit, v ⟨n,i⟩) ≤ (targetHits Q a).card * m
  calc
    _ ≤ ∑ _i ∈ hit, m := Finset.sum_le_sum (fun i _ => hv i)
    _ = hit.card*m := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hh' : (hit.card : ℝ≥0∞) ≤ (targetHits Q a).card := by exact_mod_cast hc
      gcongr

theorem packetRowWeight_finite {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (n : ℕ) (Q : Packet) (hf : ∀ x, v x < ∞) :
    packetRowWeight v a n Q < ∞ := by
  classical
  unfold packetRowWeight
  apply ENNReal.sum_lt_top.mpr
  intro i _
  split_ifs <;> simp [hf]

noncomputable def pathWeight {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ) :
    ℕ → List Packet → ℝ≥0∞
  | _, [] => 0
  | n, Q::p => packetRowWeight v a n Q + pathWeight v a (n+1) p

theorem pathWeight_append {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (n : ℕ) (p q : List Packet) :
    pathWeight v a n (p++q) =
      pathWeight v a n p + pathWeight v a (n+p.length) q := by
  induction p generalizing n with
  | nil => simp [pathWeight]
  | cons Q ps ih =>
      simp only [List.cons_append,pathWeight,ih,List.length_cons,add_assoc]
      rw [Nat.add_comm 1 ps.length]

theorem pathWeight_finite {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (n : ℕ) (p : List Packet) (hf : ∀ x, v x < ∞) :
    pathWeight v a n p < ∞ := by
  induction p generalizing n with
  | nil => simp [pathWeight]
  | cons Q q ih =>
      exact ENNReal.add_lt_top.mpr ⟨packetRowWeight_finite v a n Q hf,ih (n+1)⟩

theorem pathWeight_prefix_le {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ) (n : ℕ)
    {p q : List Packet} (h : p <+: q) :
    pathWeight v a n p ≤ pathWeight v a n q := by
  obtain ⟨r,rfl⟩ := h
  rw [pathWeight_append]
  exact le_add_of_nonneg_right (bot_le : 0 ≤ pathWeight v a (n+p.length) r)

/-- A literal old-actor avoidance condition bounds each actual finite
future packet path by its actual minimum-anchor budget. -/
theorem FixedTree.actor_path_budget {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (T : FixedTree U E k m)
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hit : ∀ t, Reach T.succ T.stem t → ∀ Q ∈ T.succ t,
      (targetHits Q a).card ≤ T.minBudget t)
    {t : Node} (ht : Reach T.succ T.stem t)
    (p : List Packet) (hp : ValidPath T.succ t p) :
    pathWeight v a t.length p ≤ pathCost T.cost t p := by
  induction p generalizing t with
  | nil => simp [pathWeight,pathCost]
  | cons Q q ih =>
      have hcard := hit t ht Q hp.1
      have hQ := T.arity t ht Q hp.1
      have hcost : packetRowWeight v a t.length Q ≤ T.cost t := by
        apply (packetRowWeight_le v a t.length Q hQ (m t.length) (hv t.length)).trans
        have hc : ((targetHits Q a).card : ℝ≥0∞) ≤ T.minBudget t := by exact_mod_cast hcard
        unfold BudgetTree.cost
        exact mul_le_mul_of_nonneg_right hc bot_le
      have hrest := ih (Reach.next ht hp.1) hp.2
      change packetRowWeight v a t.length Q + pathWeight v a (t.length+1) q ≤
        T.cost t + pathCost T.cost (child t Q) q
      have heq : (child t Q).length=t.length+1 := by simp [child,List.length_append]
      rw [← heq]
      exact add_le_add hcost hrest

/-- Every finite valid path through a uniform-budget condition has
bounded cost, because it extends to a literal actual branch. -/
theorem BudgetTree.UniformBudget.finite_path {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E k w}
    {T : BudgetTree U E k w} {ε : ℝ≥0∞} (h : T.UniformBudget ε)
    {p : List Packet} (hp : ValidPath T.succ T.stem p) :
    pathCost T.cost T.stem p ≤ ε := by
  let t := T.stem++p
  have ht := Reach.extend_path Reach.root hp
  obtain ⟨b,hb⟩ := (T.restrictStem t ht).exists_branch hu
  have hb' : IsPacketBranch T.succ (T.stem++p) b := hb
  have hab := appendBranch_valid hp hb'
  have hcost := finite_path_cost_le T.cost T.stem (appendBranch p b) p.length
  have hb0 : branchPrefix (appendBranch p b) p.length = p := by
    simpa [branchPrefix] using appendBranch_prefix p b 0
  rw [hb0] at hcost
  exact hcost.trans (h _ hab)

/-- Actual finite stem-prefix name, for every requested length. -/
def stemPrefixDigit {U E k w} (T : BudgetTree U E k w) (n : ℕ)
    (_ : n<T.stem.length) : Node := T.stem.take n

theorem stemPrefix_extends {U E k w} :
    PrefixNames.EndExtends (fun T : BudgetTree U E k w => T.stem.length)
      (stemPrefixDigit (U := U) (E := E) (k := k) (w := w)) := by
  intro P Q h
  have hp : Q.stem <+: P.stem := h.1.prefix
  refine ⟨hp.length_le,?_⟩
  intro n hn hn'
  obtain ⟨p,he⟩ := hp
  unfold stemPrefixDigit
  rw [← he,List.take_append_of_le_length hn.le]

noncomputable def genericPrefix {U E k w} (n : ℕ) (p : Node) : PacketAlgebra U E k w :=
  PrefixNames.generic (fun T : BudgetTree U E k w => T.stem.length)
    stemPrefixDigit n p

theorem genericPrefix_partition {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E k w} :
    PartitionName (genericPrefix (U := U) (E := E) (k := k) (w := w)) :=
  PrefixNames.partition _ _ stemPrefix_extends (stem_length_dense hu)

theorem genericPrefix_decides {U E k w} (T : BudgetTree U E k w)
    (n : ℕ) (hn : n<T.stem.length) :
    cone T ≤ genericPrefix n (T.stem.take n) :=
  PrefixNames.decides (fun Q : BudgetTree U E k w => Q.stem.length)
    (stemPrefixDigit (U := U) (E := E) (k := k) (w := w)) (p := T) hn

/-- Boolean value of having a finite sum of the old actor's literal
weighted preimage rows, expressed by bounded nonnegative partial sums. -/
noncomputable def oldActorSummable {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ) :
    PacketAlgebra U E (fun t => k t.length) (fun t => m t.length) :=
  ⨆ B : ℕ, ⨅ N : ℕ, event (genericPrefix N)
    (fun p => pathWeight v a 0 p ≤ (B : ℝ≥0∞))

/-- Actual completion forces summability of every old actor's preimage.
No external branch-convergence assertion is needed. -/
theorem old_actor_forced_summable {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E : Set (Set ℕ)}
    {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (a : Set ℕ)
    (ha : aᶜ ∈ U) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hf : ∀ x, v x < ∞) :
    (oldActorSummable (U := U) (E := E) (m := m) v a) = ⊤ := by
  classical
  have hlocal : ∀ T : FixedTree U E k m, ∃ R ≤ T, cone R ≤ oldActorSummable v a := by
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
    exact ⟨P',hPP',(genericPrefix_decides P' N hN).trans
      (le_iSup_of_le _ (le_iSup_of_le hpref le_rfl))⟩
  apply top_unique
  by_contra hn
  have hpos : (oldActorSummable (U := U) (E := E) (m := m) v a)ᶜ ≠ ⊥ := by
    intro he
    exact hn (compl_eq_bot.mp he).ge
  obtain ⟨_,⟨T,rfl⟩,hT⟩ := cone_dense.2 _ hpos
  obtain ⟨R,hRT,hR⟩ := hlocal T
  exact cone_pos R (bot_unique ((le_inf hR ((cone_mono hRT).trans hT)).trans (inf_compl_eq_bot).le))

#print axioms packetPoint_injective
#print axioms genericPrefix_partition
#print axioms old_actor_forced_summable

end Formalizations.MeetingMADNegative


