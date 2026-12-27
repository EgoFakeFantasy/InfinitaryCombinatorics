import Formalizations.MeetingMADNegative.BooleanPoison

/-!
# Actual arbitrary intermediate slalom name poison

The menu is itself an arbitrary Boolean name in the intermediate
regular-open completion. Every surviving successor genuinely decides
its menu. The physical poison therefore survives future extensions.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

abbrev MenuAt (k h : ℕ → ℕ) (n : ℕ) :=
  {M : Finset (Finset (Fin (k n))) // M.card ≤ h n}

instance {k h : ℕ → ℕ} {n : ℕ} : Nonempty (MenuAt k h n) :=
  ⟨⟨∅,by simp⟩⟩

/-- Simultaneously decide the menu for every actual successor before
refining the tree; then perform the single-actor literal poison. -/
theorem BudgetTree.poison_menu_name {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : ℕ → ℕ} {m : ℕ → ℝ≥0∞}
    (madHit : ∀ H : Set ℕ, UnboundedCarrier H →
      ∃ a ∈ E, UnboundedCarrier (a ∩ H))
    (hEa : ∀ a ∈ E, aᶜ ∈ U)
    (h : ℕ → ℕ) (hm : ∀ n, m n < ∞)
    (hWeight : (∑' n, (h n : ℝ≥0∞)*m n) < ∞)
    (V : (n : ℕ) → MenuAt k h n → PacketAlgebra U E
        (fun t => k t.length) (fun t => m t.length))
    (hV : ∀ n, (⨆ M, V n M) = ⊤)
    (T : FixedTree U E k m) :
    ∃ a ∈ E, ∃ S : FixedTree U E k m,
      S.stem=T.stem ∧ S.Stronger T ∧
      ∀ t, ∀ ht : Reach S.succ S.stem t, ∀ Q, ∀ hQ : Q ∈ S.succ t,
        ∃ M : MenuAt k h t.length,
          cone (S.restrictStem (child t Q) (Reach.next ht hQ)) ≤ V t.length M ∧
          ∀ B ∈ M.val, S.minBudget t+h t.length < B.card →
            ∃ i ∈ B, packetPoint Q i ∈ a ∧ t.length < packetPoint Q i := by
  classical
  let n (P : FixedTree U E k m) := P.stem.length-1
  let Result (P : FixedTree U E k m) : Prop :=
    ∃ M : MenuAt k h (n P), cone P ≤ V (n P) M
  have hmono : ∀ P Q : FixedTree U E k m, Q.Stronger P → Q.stem=P.stem →
      Result P → Result Q := by
    intro P Q hQP hstem hP
    obtain ⟨M,hM⟩ := hP
    unfold Result n
    rw [hstem]
    exact ⟨M,(cone_mono hQP).trans hM⟩
  have hbase : ∀ ε : ℝ≥0∞, 0 < ε → ∀ P : FixedTree U E k m,
      ∃ G : GraftedFront P (fun _ => True) ε P.stem, Result G.tree := by
    intro ε he P
    let _ : Finite (MenuAt k h (n P)) := inferInstance
    obtain ⟨M,G,hM⟩ := P.pure_decide_finite hu hs (V (n P))
      (hV (n P)) (fun t => hm t.length) he
    refine ⟨G.forget,?_⟩
    unfold Result n
    change ∃ M : MenuAt k h (G.tree.stem.length-1), cone G.tree ≤ V (G.tree.stem.length-1) M
    rw [G.stem_eq]
    exact ⟨M,hM⟩
  obtain ⟨δ,hδ,hδsum⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  obtain ⟨R,hRTstem,hRT,read⟩ := BudgetTree.all_node_reads Result hmono hbase
    (fun t => hm t.length) (fun j => δ j) (fun j => ENNReal.coe_pos.mpr (hδ j))
    (hδsum.trans ENNReal.one_lt_top) T
  let I := {p : Node × Packet // Reach R.succ R.stem p.1 ∧ p.2 ∈ R.succ p.1}
  have hread (i : I) : ∃ M : MenuAt k h i.val.1.length,
      cone (R.restrictStem (child i.val.1 i.val.2)
        (Reach.next i.property.1 i.property.2)) ≤ V i.val.1.length M := by
    have hh := read _ (Reach.next i.property.1 i.property.2)
    have hn : n (R.restrictStem (child i.val.1 i.val.2) (Reach.next i.property.1 i.property.2)) = i.val.1.length := by
      simp [n,BudgetTree.restrictStem,child]
    unfold Result at hh
    rw [hn] at hh
    exact hh
  choose M hM using hread
  let menu (t : Node) (Q : Packet) : Finset (Finset ℕ) :=
    if ht : Reach R.succ R.stem t ∧ Q ∈ R.succ t then
      (M ⟨(t,Q),ht⟩).val.image (fun B => B.image (packetPoint Q))
    else ∅
  have hwid : ∀ t, Reach R.succ R.stem t → ∀ Q ∈ R.succ t,
      (menu t Q).card ≤ h t.length := by
    intro t ht Q hQ
    unfold menu
    rw [dite_eq_left ⟨ht,hQ⟩]
    exact Finset.card_image_le.trans (M ⟨(t,Q),⟨ht,hQ⟩⟩).property
  have hsubMenu : ∀ t, Reach R.succ R.stem t →
      ∀ Q ∈ R.succ t, ∀ B ∈ menu t Q, B ⊆ Q := by
    intro t ht Q hQ B hB x hx
    unfold menu at hB
    rw [dite_eq_left ⟨ht,hQ⟩] at hB
    obtain ⟨B₀,hB₀,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact packetPoint_mem (R.arity t ht Q hQ) i
  have hAdd : ∀ b, IsPacketBranch R.succ R.stem b →
      (∑' j, (h (R.stem++branchPrefix b j).length : ℝ≥0∞)*
        m (R.stem++branchPrefix b j).length) < ∞ := by
    intro b _
    simp only [List.length_append,List.length_ofFn]
    exact (shifted_tsum_le (fun n => (h n : ℝ≥0∞)*m n) R.stem.length).trans_lt hWeight
  obtain ⟨a,ha,S,hSRstem,hSR,poison⟩ := R.poison_refinement hu hs madHit hEa
    (fun t => h t.length) menu hwid hsubMenu hAdd
  refine ⟨a,ha,S,hSRstem.trans hRTstem,hSR.trans hRT,?_⟩
  intro t ht Q hQ
  have htR := hSR.reach ht
  have hQR := hSR.2 t ht hQ
  let i : I := ⟨(t,Q),htR,hQR⟩
  have hmono : (S.restrictStem (child t Q) (Reach.next ht hQ)).Stronger
      (R.restrictStem (child t Q) (Reach.next htR hQR)) := by
    refine ⟨Reach.root,?_⟩
    intro u hu'
    exact hSR.2 u ((Reach.next ht hQ).trans_same hu')
  refine ⟨M i,(cone_mono hmono).trans (hM i),?_⟩
  intro B hB hhigh
  have hMenu : B.image (packetPoint Q) ∈ menu t Q := by
    unfold menu
    rw [dite_eq_left ⟨htR,hQR⟩]
    exact Finset.mem_image.mpr ⟨B,hB,rfl⟩
  have hcard : (B.image (packetPoint Q)).card=B.card :=
    Finset.card_image_of_injective _ (packetPoint_injective (S.arity t ht Q hQ))
  obtain ⟨x,hx,hxa,hcut⟩ := (poison t ht).2.2 Q hQ _ hMenu (hcard.symm ▸ hhigh)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i,hi,hxa,hcut⟩

#print axioms BudgetTree.poison_menu_name
end Formalizations.MeetingMADNegative
