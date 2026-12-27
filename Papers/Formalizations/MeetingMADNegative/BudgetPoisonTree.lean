import Formalizations.MeetingMADNegative.BudgetCondition
import Formalizations.MeetingMADNegative.CountablePoison

/-!
# Genuine budget-preserving poison refinement of rich packet conditions

The only input still supplied by forcing-name machinery is the already
decided literal menu at every actual successor. The tree refinement
itself, the single old actor, the actual new minimum-budget bounds, and
the all-branch weighted conditionhood are constructed here.
-/
namespace Formalizations.MeetingMADNegative
open Filter
open scoped ENNReal BigOperators

def RichLift.widenAnchors {Y F F' : Set ℕ} {k r : ℕ}
    (L : RichLift Y F k r) (h : F ⊆ F') (hd : Disjoint Y F') :
    RichLift Y F' k r where
  disjoint := hd
  proper := L.proper
  packet := L.packet
  card_eq := L.card_eq
  base_subset := L.base_subset
  extras_mem p x hx hraw := h (L.extras_mem p x hx hraw)

/-- Tree-level poison for countably many actual nodes: the new tree is a
genuine pure condition, only literal old packets are retained, and the
increase in minimum anchors is bounded by the menu width at each node. -/
theorem BudgetTree.poison_refinement {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (madHit : ∀ H : Set ℕ, UnboundedCarrier H →
      ∃ a ∈ E, UnboundedCarrier (a ∩ H))
    (hEa : ∀ a ∈ E, aᶜ ∈ U)
    (T : BudgetTree U E k w)
    (width : Node → ℕ) (menu : Node → Packet → Finset (Finset ℕ))
    (hwidth : ∀ t, Reach T.succ T.stem t → ∀ Q ∈ T.succ t, (menu t Q).card ≤ width t)
    (hsubMenu : ∀ t, Reach T.succ T.stem t →
      ∀ Q ∈ T.succ t, ∀ B ∈ menu t Q, B ⊆ Q)
    (addBudget : ∀ b, IsPacketBranch T.succ T.stem b →
      (∑' n, (width (T.stem++branchPrefix b n) : ℝ≥0∞) *
        w (T.stem++branchPrefix b n)) < ∞) :
    ∃ a ∈ E, ∃ T' : BudgetTree U E k w,
      T'.stem = T.stem ∧ T'.Stronger T ∧
      ∀ t, Reach T'.succ T'.stem t →
        T.minBudget t ≤ T'.minBudget t ∧
        T'.minBudget t ≤ T.minBudget t + width t ∧
        ∀ Q ∈ T'.succ t, ∀ B ∈ menu t Q,
          T'.minBudget t + width t < B.card →
          ∃ x ∈ B, x ∈ a ∧ t.length < x := by
  classical
  let I := {t : Node // Reach T.succ T.stem t}
  let _ : Nonempty I := ⟨⟨T.stem,Reach.root⟩⟩
  have hlocal : ∀ i : I, ∃ (Y : Set ℕ) (F : Set (Set ℕ)), Y ∈ U ∧
      F.Finite ∧ F ⊆ E ∧ ∃ L : RichLift Y (⋃₀ F) (k i.val) (T.minBudget i.val),
        ∀ p, L.packet p ∈ T.succ i.val := fun i => (T.localRich i.val i.property).1
  choose Y F hY hfin hFE L hL using hlocal
  let D : RichMenuArray I :=
    { Y := Y
      anchors := fun i => ⋃₀ F i
      size := fun i => k i.val
      oldBudget := fun i => T.minBudget i.val
      menuWidth := fun i => width i.val
      cutoff := fun i => i.val.length
      lift := L
      menu := fun i => menu i.val
      width i p := hwidth i.val i.property _ (hL i p)
      subset i p B hB := hsubMenu i.val i.property _ (hL i p) B hB }
  obtain ⟨a,ha,out,hout⟩ := countable_literal_poison U hu hs E madHit hEa D hY
  let S' : Node → Set Packet := fun t =>
    if ht : Reach T.succ T.stem t then Set.range (out ⟨t,ht⟩).lift.packet else ∅
  have hS' (i : I) : S' i.val = Set.range (out i).lift.packet := by
    unfold S'
    rw [dite_eq_left i.property]
  have hsub : ∀ t, S' t ⊆ T.succ t := by
    intro t Q hQ
    by_cases ht : Reach T.succ T.stem t
    · rw [show S' t = Set.range (out ⟨t,ht⟩).lift.packet from hS' ⟨t,ht⟩] at hQ
      obtain ⟨p,rfl⟩ := hQ
      obtain ⟨q,hq⟩ := (out ⟨t,ht⟩).literal p
      exact hq ▸ hL ⟨t,ht⟩ q
    · simp [S',ht] at hQ
  have hRich (i : I) :
      RichAt U E (k i.val) (T.minBudget i.val+(out i).extra) (S' i.val) := by
    let R := out i
    have hpool : (⋃₀ F i) ∪ R.anchorPool ⊆ ⋃₀ insert a (F i) := by
      rw [Set.sUnion_insert]
      intro x hx
      rcases hx with h | h
      · exact Or.inr h
      · exact Or.inl (R.anchorPool_sub h)
    have hdis : Disjoint R.carrier (⋃₀ insert a (F i)) := by
      rw [Set.sUnion_insert,Set.disjoint_union_right]
      exact ⟨R.actor_disjoint,R.lift.disjoint.mono_right Set.subset_union_left⟩
    let L' := R.lift.widenAnchors hpool hdis
    refine ⟨R.carrier,insert a (F i),hout i,(hfin i).insert a,
      Set.insert_subset_iff.mpr ⟨ha,hFE i⟩,L',?_⟩
    intro p
    rw [hS' i]
    exact ⟨p,rfl⟩
  have hmin : ∀ i : I, ∃ s : ℕ,
      MinRichAt U E (k i.val) s (S' i.val) ∧
      T.minBudget i.val ≤ s ∧ s ≤ T.minBudget i.val+width i.val := by
    intro i
    let h := (show ∃ j, RichAt U E (k i.val) j (S' i.val) from ⟨_,hRich i⟩)
    let s := Nat.find h
    have hs' : MinRichAt U E (k i.val) s (S' i.val) :=
      ⟨Nat.find_spec h,fun j hj => Nat.find_min h hj⟩
    have hlo := minRich_mono (T.localRich i.val i.property) hs' (hsub i.val)
    have hhi : s ≤ T.minBudget i.val + (out i).extra := Nat.find_min' h (hRich i)
    exact ⟨s,hs',hlo,hhi.trans (Nat.add_le_add_left (out i).extra_le _)⟩
  choose s hmins hlo hhi using hmin
  let r' : Node → ℕ := fun t =>
    if ht : Reach T.succ T.stem t then s ⟨t,ht⟩ else T.minBudget t
  have hr' (i : I) : r' i.val = s i := by
    unfold r'
    rw [dite_eq_left i.property]
  have hreach : ∀ t, Reach S' T.stem t → Reach T.succ T.stem t :=
    fun t ht => ht.mono hsub
  have hnewmin : ∀ t, Reach S' T.stem t → MinRichAt U E (k t) (r' t) (S' t) := by
    intro t ht
    let i : I := ⟨t,hreach t ht⟩
    rw [show r' t = s i from hr' i]
    exact hmins i
  have hnewlo : ∀ t, Reach S' T.stem t → T.minBudget t ≤ r' t := by
    intro t ht
    let i : I := ⟨t,hreach t ht⟩
    rw [show r' t = s i from hr' i]
    exact hlo i
  have hnewhi : ∀ t, Reach S' T.stem t → r' t ≤ T.minBudget t+width t := by
    intro t ht
    let i : I := ⟨t,hreach t ht⟩
    rw [show r' t = s i from hr' i]
    exact hhi i
  let T' : BudgetTree U E k w :=
    { stem := T.stem
      succ := S'
      minBudget := r'
      arity t ht Q hQ := T.arity t (hreach t ht) Q (hsub t hQ)
      localRich := hnewmin
      branchFinite := by
        intro b hb
        have hb0 : IsPacketBranch T.succ T.stem b :=
          fun n => (hb n).restrict Reach.root (fun t _ => hsub t)
        exact anchor_budget_add
          (fun n => w (T.stem++branchPrefix b n))
          (fun n => T.minBudget (T.stem++branchPrefix b n))
          (fun n => width (T.stem++branchPrefix b n))
          (fun n => r' (T.stem++branchPrefix b n))
          (T.branchFinite b hb0) (addBudget b hb0)
          (fun n => hnewhi _ (Reach.extend_path Reach.root (hb n))) }
  refine ⟨a,ha,T',rfl,⟨Reach.root,fun t _ => hsub t⟩,?_⟩
  intro t ht
  refine ⟨hnewlo t ht,hnewhi t ht,?_⟩
  intro Q hQ B hB hlarge
  let i : I := ⟨t,hreach t ht⟩
  change Q ∈ S' t at hQ
  rw [show S' t = Set.range (out i).lift.packet from hS' i] at hQ
  obtain ⟨p,rfl⟩ := hQ
  have hhigh : T.minBudget t + width t < B.card :=
    (Nat.add_le_add_right (hnewlo t ht) _).trans_lt hlarge
  exact (out i).hit p B hB hhigh

#print axioms BudgetTree.poison_refinement

end Formalizations.MeetingMADNegative


