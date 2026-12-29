import InfinitaryCombinatorics.MAD.ChainDetection
import InfinitaryCombinatorics.Invariants.Classical

/-!
# The exact size of a detecting family for a decreasing chain

A detecting family consists of pseudointersections and meets every
infinite pseudointersection infinitely often in at least one member.
When the chain keeps losing infinitely many points, the least size
is the bounding number. Once the chain stabilizes modulo finite sets,
a single level suffices.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants

variable {D : ℕ → Set ℕ} {C : Set (Set ℕ)}

/-- Take the nth point in a later loss, above all errors already
controlled by a single eventual bound. -/
theorem chain_escape_of_lt_boundingNumber (dec : Antitone D)
    (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) (hc : #C < boundingNumber)
    (small : ∀ c ∈ C, (chainPIdeal D).Small (· ∈ c)) :
    ∃ s : Set ℕ, s.Infinite ∧ (chainPIdeal D).Small (· ∈ s) ∧ ∀ c ∈ C, (s ∩ c).Finite := by
  choose m _later loss using gap
  have err (c : C) (n : ℕ) : (c.val \ D (m n)).Finite :=
    (chainPIdeal_small D _).mp (small _ c.property) (m n)
  choose h bound using fun c n => (err c n).bddAbove
  obtain ⟨g,dom⟩ := bounding_of_card_lt hc h
  choose x mem high using fun n => (loss n).exists_gt (max n (g n))
  refine ⟨range x,?_,(chainPIdeal_small D _).mpr ?_,?_⟩
  · intro fin
    obtain ⟨N,upper⟩ := fin.bddAbove
    exact (high N).not_ge ((upper (mem_range_self N)).trans (le_max_left _ _))
  · intro k
    apply ((finite_Iio k).image x).subset
    rintro _ ⟨⟨n,rfl⟩,out⟩
    exact ⟨n,lt_of_not_ge (fun le => out (dec le (mem n).1)),rfl⟩
  intro c hc'
  let b : C := ⟨c,hc'⟩
  obtain ⟨N,late⟩ := dom b
  apply ((finite_Iio N).image x).subset
  rintro _ ⟨⟨n,rfl⟩,hit⟩
  have le : x n ≤ h b n := bound b n ⟨hit,(mem n).2⟩
  refine ⟨n,show n < N from lt_of_not_ge (fun hn => (high n).not_ge ?_),rfl⟩
  exact (le.trans (late n hn)).trans (le_max_right _ _)

def DetectsChain (D : ℕ → Set ℕ) (C : Set (Set ℕ)) : Prop :=
  (∀ c ∈ C, (chainPIdeal D).Small (· ∈ c)) ∧
    ∀ s : Set ℕ, s.Infinite → (chainPIdeal D).Small (· ∈ s) → ∃ c ∈ C, (s ∩ c).Infinite

private theorem infinite_level {s : Set ℕ} (inf : s.Infinite)
    (small : (chainPIdeal D).Small (· ∈ s)) (n : ℕ) : (s ∩ D n).Infinite := by
  apply (inf.sdiff ((chainPIdeal_small _ _).mp small n)).mono
  exact fun _ m => ⟨m.1,Classical.byContradiction fun out => m.2 ⟨m.1,out⟩⟩

/-- The cuts from any least unbounded family suffice for all infinite
pseudointersections of the chain. -/
theorem chain_detection_upper (dec : Antitone D) :
    ∃ C, DetectsChain D C ∧ #C ≤ boundingNumber := by
  obtain ⟨F,unb,size⟩ := (show boundingNumber ∈ unboundedCardinals from
    csInf_mem unboundedCardinals_nonempty)
  refine ⟨chainCut D '' F,⟨?_,?_⟩,mk_image_le.trans_eq size⟩
  · rintro _ ⟨f,_,rfl⟩
    exact chainCut_small dec f
  intro s inf small
  choose g mem high using fun n => infinite_tail_point (infinite_level inf small n) n
  by_contra miss
  apply unb
  refine ⟨g,fun f hf => ?_⟩
  have fin : (s ∩ chainCut D f).Finite :=
    Classical.byContradiction fun h => miss ⟨_,mem_image_of_mem (chainCut D) hf,h⟩
  obtain ⟨N,upper⟩ := fin.bddAbove
  refine ⟨N+1,fun n hn => le_of_not_gt fun lt => ?_⟩
  have le : g n ≤ N := upper ⟨(mem n).1,mem_iUnion.mpr ⟨n,(mem n).2,lt⟩⟩
  exact Nat.not_succ_le_self N (hn.trans ((high n).trans le))

theorem chain_detection_minimum (dec : Antitone D)
    (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) :
    minimumSize (DetectsChain D) = boundingNumber ∧
      ∃ C, DetectsChain D C ∧ #C = boundingNumber := by
  obtain ⟨B,detect,size⟩ := chain_detection_upper dec
  obtain ⟨C,hc,eq⟩ := minimumSize_attained (P := DetectsChain D) ⟨B,detect⟩
  have low : boundingNumber ≤ #C := by
    apply le_of_not_gt
    intro lt
    obtain ⟨s,inf,small,avoid⟩ := chain_escape_of_lt_boundingNumber dec gap lt hc.1
    obtain ⟨c,mem,hit⟩ := hc.2 s inf small
    exact hit (avoid c mem)
  have exactSize := le_antisymm ((minimumSize_le detect).trans size) (low.trans_eq eq)
  exact ⟨exactSize,C,hc,eq.trans exactSize⟩

theorem chain_detection_stable (dec : Antitone D) {n : ℕ}
    (stable : ∀ m > n, (D n \ D m).Finite) : DetectsChain D {D n} := by
  refine ⟨?_,fun _ inf small => ⟨D n,mem_singleton _,infinite_level inf small n⟩⟩
  rintro c (rfl : c = D n)
  refine (chainPIdeal_small _ _).mpr fun m => ?_
  rcases le_or_gt m n with le | gt
  · exact almostSubset_of_subset (dec le)
  exact stable m gt

end InfinitaryCombinatorics.SetIdeal
