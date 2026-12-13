import InfinitaryCombinatorics.Invariants.Bounding
import InfinitaryCombinatorics.MAD.Completion

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

open MADTheory

/-- The usual diagonal proof of b ≤ a, with no external cardinal comparison. -/
theorem infinite_ad_not_mad_of_bounding {A : Set (Set ℕ)}
    (hA : R0.AlmostDisjoint A) (hb : Bounding A) : ¬ MAD A := by
  classical
  let e : ℕ ↪ A := hA.1.natEmbedding A
  let f : ℕ → Set ℕ := fun n => (e n).val
  have hfi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hp : ∀ n m, n ≠ m → (f n ∩ f m).Finite :=
    fun n m h => hA.2.2 _ (e n).property _ (e m).property (fun hh => h (hfi hh))
  let E := partitionPart f
  have hEinf (n) : (E n).Infinite := partitionPart_infinite f hp (fun n => hA.2.1 _ (e n).property) n
  have hfin (a : A) (n) (hne : a.val ≠ f n) : (a.val ∩ E n).Finite := by
    have hf := hA.2.2 _ a.property _ (e n).property hne
    have he := (partitionPart_almostEqual f hp n).1
    apply (hf.union he).subset
    intro x hx
    by_cases hh : x ∈ f n
    · exact Or.inl ⟨hx.1,hh⟩
    · exact Or.inr ⟨hx.2,hh⟩
  have hd : ∀ a : A, ∀ n, ∃ d, a.val ≠ f n → ∀ x ∈ a.val ∩ E n, x < d := by
    intro a n
    by_cases hh : a.val = f n
    · exact ⟨0,fun hn => (hn hh).elim⟩
    · obtain ⟨d,hd⟩ := (hfin a n hh).bddAbove
      exact ⟨d+1,fun _ x hx => Nat.lt_succ_of_le (hd hx)⟩
  choose d hd using hd
  obtain ⟨g,hg⟩ := hb d
  have hx : ∀ n, ∃ x ∈ E n, g n ≤ x := fun n => infinite_tail_point (hEinf n) (g n)
  choose x hx hgx using hx
  have hxi : Function.Injective x := by
    intro n m hh
    have hn : partitionOwner f (x n) = n := hx n
    have hm : partitionOwner f (x m) = m := hx m
    rw [hh] at hn
    exact hn.symm.trans hm
  have hX : (range x).Infinite := infinite_range_of_injective hxi
  have horth (a : A) : (range x ∩ a.val).Finite := by
    obtain ⟨N,hN⟩ := hg a
    have hex : {n | f n = a.val}.Finite := (finite_singleton a.val).preimage hfi.injOn
    apply (((finite_lt_nat N).image x).union (hex.image x)).subset
    rintro y ⟨⟨n,rfl⟩,hya⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n,hn,rfl⟩
    · by_cases heq : f n = a.val
      · exact Or.inr ⟨n,heq,rfl⟩
      · have hneg := hd a n (Ne.symm heq) (x n) ⟨hya,hx n⟩
        have hbound := hN n (Nat.le_of_not_gt hn)
        have hlarge := hgx n
        omega
  intro hmad
  obtain ⟨a,ha,hi⟩ := hmad.2 (range x) hX
  exact hi (horth ⟨a,ha⟩)

lemma boundingNumber_le_mad_card {M : Set (Set ℕ)} (hM : MAD M) :
    boundingNumber ≤ #M := by
  by_contra h
  exact infinite_ad_not_mad_of_bounding hM.1 (bounding_of_card_lt (lt_of_not_ge h)) hM

lemma boundingNumber_le_almostDisjointnessNumber : boundingNumber ≤ almostDisjointnessNumber := by
  obtain ⟨M,hM,hc⟩ := exists_minimum_mad_nat
  exact hc ▸ boundingNumber_le_mad_card hM

end InfinitaryCombinatorics.Invariants
