import InfinitaryCombinatorics.PCF.FiniteRowPackets

/-!
# Reflecting a finite packet of generators to a larger cut

Finite packets permit more than one target height. The finite bound
at the intermediate cuts is what permits a common choice of the
intermediate cut even when the final cut has countable cofinality.
Compare Gitik–Schindler–Shelah, Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] {k : I → Cardinal.{u}} {C E : Set I}
  {B : Cardinal.{u} → Set (I × ℕ)} {i j ε : I} {n r : ℕ}

/-- The cutoff and the finite bound on packet heights need not
be uniform in n. -/
def HighPackets (k : I → Cardinal.{u}) (B : Cardinal.{u} → Set (I × ℕ))
    (C : Set I) (i : I) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ ε < i, ∃ r, RowPacket k B C i n ε r

/-- All sufficiently high rows are eventually in the ω+1 generator,
though the cutoff can depend on the row. -/
theorem HighPackets.rows (h : HighPackets k B C i)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j)
    (hB : JechSystem (rowArray k) B)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i))) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ ε < i, ∀ j ∈ C, ε < j → j < i →
      (j,n+1) ∈ B (Order.succ (omegaStep (k i))) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := omegaStep_tail (hk i) (rowArray_regular hk) (rowArray_progressive hk hp)
    hw (r := fun n => (i,n+1)) (fun _ => rfl) (hB.generates _)
  refine ⟨max s t,fun n hn => ?_⟩
  obtain ⟨ε,hε,r,hr⟩ := hs n ((le_max_left _ _).trans hn)
  refine ⟨ε,hε,fun j hj he hji => ?_⟩
  obtain ⟨m,hm,_,hmem⟩ := hr j hj he hji
  exact hB.transitive _ (i,m+1) (ht _ (((le_max_right _ _).trans hn).trans hm)) hmem

/-- At a limit point of E, use the packet at a single earlier
point of E for all the possible choices of height. -/
theorem RowPacket.reflect (hB : JechSystem (rowArray k) B)
    (he : E ⊆ C) (hi : i ∈ StrictLimitPoints E)
    (hj : j ∈ C) (hle : ε < j) (hji : j < i)
    (hb : ∀ t ∈ E, RowPacket k B C t n ε r)
    (h : ∀ m ≥ n, ∃ α < i, ∀ t ∈ C, α < t → t < i →
      (t,m+1) ∈ B (Order.succ (omegaStep (k i)))) :
    (j,n+1) ∈ B (Order.succ (omegaStep (k i))) := by
  have joint (s : ℕ) : ∃ β < i, j ≤ β ∧ ∀ m ≥ n, m < s → ∀ t ∈ C, β < t → t < i →
      (t,m+1) ∈ B (Order.succ (omegaStep (k i))) := by
    induction s with
    | zero => exact ⟨j,hji,le_rfl,fun _ _ hm => (Nat.not_lt_zero _ hm).elim⟩
    | succ s ih =>
      obtain ⟨β,hβ,hjβ,hu⟩ := ih
      by_cases hn : n ≤ s
      · obtain ⟨α,hα,ha⟩ := h s hn
        refine ⟨max α β,max_lt hα hβ,hjβ.trans (le_max_right _ _),?_⟩
        intro m hm hms t ht hbt hti
        rcases (Nat.le_of_lt_succ hms).eq_or_lt with hme | hml
        · subst m
          exact ha _ ht ((le_max_left _ _).trans_lt hbt) hti
        exact hu m hm hml t ht ((le_max_right _ _).trans_lt hbt) hti
      exact ⟨β,hβ,hjβ,fun _ hm hms => (hn (hm.trans (Nat.le_of_lt_succ hms))).elim⟩
  obtain ⟨β,hβ,hjβ,hu⟩ := joint (r+1)
  obtain ⟨t,ht,hbt,hti⟩ := hi.2 _ hβ
  obtain ⟨m,hm,hml,hmem⟩ := hb t ht j hj hle (hjβ.trans_lt hbt)
  exact hB.transitive _ (t,m+1) (hu m hm (Nat.lt_succ_of_le hml) t (he ht) hbt hti) hmem

end InfinitaryCombinatorics.PCF
