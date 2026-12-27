import Formalizations.MeetingMADNegative.OrderedInsertion
import Formalizations.MeetingMADNegative.SelectiveCarrier
import Mathlib.Tactic

namespace Formalizations.MeetingMADNegative
open Filter

def UnboundedCarrier (a : Set ℕ) : Prop := ∀ n : ℕ, ∃ x ∈ a, n < x

theorem gapRoom_unbounded {a : Set ℕ} (ha : UnboundedCarrier a) (r lo : ℕ) :
    GapRoom a r lo none := by
  induction r generalizing lo with
  | zero => exact ⟨[],List.Pairwise.nil,rfl,by simp⟩
  | succ r ih =>
      obtain ⟨x,hxa,hx⟩ := ha lo
      obtain ⟨l,hsort,hlen,hm⟩ := ih x
      have habove : ∀ y ∈ l, x < y := fun y hy => (hm y hy).2.1
      refine ⟨x::l,List.pairwise_cons.mpr ⟨habove,hsort⟩,by simp [hlen],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hxa,hx,by simp⟩
      · exact ⟨(hm y hy).1,hx.trans (habove y hy),by simp⟩

/-- An unbounded anchor pool has a finite upper cutoff for each finite
requested reservoir. -/
theorem gapRoom_bounded {a : Set ℕ} (ha : UnboundedCarrier a) (r lo : ℕ) :
    ∃ hi : ℕ, GapRoom a r lo (some hi) := by
  obtain ⟨l,hsort,hlen,hm⟩ := gapRoom_unbounded ha r lo
  refine ⟨l.sum+1,l,hsort,hlen,?_⟩
  intro x hx
  have hle : x ≤ l.sum := List.single_le_sum (fun n hn => Nat.zero_le n) x hx
  exact ⟨(hm x hx).1,(hm x hx).2.1,by intro u hu; cases hu; omega⟩

theorem GapRoom.raise_ceiling {a : Set ℕ} {r lo hi hi' : ℕ}
    (h : GapRoom a r lo (some hi)) (hle : hi ≤ hi') :
    GapRoom a r lo (some hi') := by
  obtain ⟨l,hsort,hlen,hmem⟩ := h
  exact ⟨l,hsort,hlen,fun x hx => ⟨(hmem x hx).1,(hmem x hx).2.1,
    fun u hu => by cases hu; exact ((hmem x hx).2.2 hi rfl).trans_le hle⟩⟩

/-- The same selective carrier works for every finite anchor budget and
every lower cutoff, after discarding finitely many of its points.  The
anchors may be chosen from an old actor intersected with the *common*
carrier, while all free points avoid that actor. -/
theorem selective_all_spacing (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {Y a : Set ℕ} (hy : Y ∈ U) (ha : UnboundedCarrier a)
    (hd : aᶜ ∈ U) :
    ∃ H : Set ℕ, H ∈ U ∧ H ⊆ Y ∧ Disjoint H a ∧
      ∀ r lo : ℕ, ∃ cutoff : ℕ, ∀ p : List ℕ,
        p.Pairwise (· < ·) → (∀ x ∈ p, x ∈ H ∧ cutoff < x) →
        Spacing a r lo p := by
  classical
  choose f hf using (fun n : ℕ => gapRoom_bounded ha n n)
  obtain ⟨H,hH,hsub,hgap⟩ := selective_gap_bound U hu hs
    (inter_mem hy hd) f
  have hd' : Disjoint H a := Set.disjoint_left.mpr
    (fun x hx hxa => (hsub hx).2 hxa)
  refine ⟨H,hH,hsub.trans Set.inter_subset_left,hd',?_⟩
  intro r lo
  obtain ⟨hi,hinit⟩ := gapRoom_bounded ha r lo
  let cutoff := max (max r lo) hi
  refine ⟨cutoff,?_⟩
  have htail : ∀ (b : List ℕ) (x : ℕ), x ∈ H → cutoff < x →
      b.Pairwise (· < ·) → (∀ z ∈ b, z ∈ H ∧ cutoff < z) →
      (∀ z ∈ b, x < z) → Spacing a r x b := by
    intro b
    induction b with
    | nil =>
        intro x _ _ _ _ _
        exact gapRoom_unbounded ha r x
    | cons y ys ih =>
        intro x hx hcx hsort hmem habove
        have hxy := habove y List.mem_cons_self
        have hy' := hmem y List.mem_cons_self
        have hrx : r ≤ x := by dsimp [cutoff] at hcx; omega
        have hroom : GapRoom a r x (some y) :=
          ((hf x).mono hrx).raise_ceiling (hgap x hx y hy'.1 hxy).le
        exact ⟨hxy,hroom,ih y hy'.1 hy'.2
          (List.pairwise_cons.mp hsort).2
          (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
          (List.pairwise_cons.mp hsort).1⟩
  intro p hsort hp
  cases p with
  | nil => exact gapRoom_unbounded ha r lo
  | cons x xs =>
      have hx := hp x List.mem_cons_self
      have hlox : lo < x := by dsimp [cutoff] at hx; omega
      have hhix : hi ≤ x := by dsimp [cutoff] at hx; omega
      exact ⟨hlox,hinit.raise_ceiling hhix,
        htail xs x hx.1 hx.2 (List.pairwise_cons.mp hsort).2
          (fun z hz => hp z (List.mem_cons_of_mem _ hz))
          (List.pairwise_cons.mp hsort).1⟩

#print axioms gapRoom_unbounded
#print axioms gapRoom_bounded
#print axioms selective_all_spacing

end Formalizations.MeetingMADNegative
