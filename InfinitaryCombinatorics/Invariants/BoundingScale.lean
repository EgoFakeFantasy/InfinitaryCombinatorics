import InfinitaryCombinatorics.PCF.EscapingRows

/-!
# A monotone unbounded family of length 𝔟

Before taking running maxima, use the increasing envelope to stay above
both the enumerated functions and the identity. Once the current index
exceeds the earlier function's exceptional prefix, this prefix cannot
affect strict comparison of the two running maxima.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

theorem increasing_unbounded_family :
    ∃ f : boundingNumber.ord.ToType → ℕ → ℕ, (∀ i, Monotone (f i)) ∧
      (∀ i j, i < j → {n | f j n ≤ f i n}.Finite) ∧
      ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite := by
  obtain ⟨F,unbounded,size⟩ := csInf_mem unboundedCardinals_nonempty
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType boundingNumber).trans size.symm)
  obtain ⟨u,above,strict⟩ := PCF.OrdinalProduct.increasing_envelope
    (fun i n => max ((e i).val n) n)
  let f (i : boundingNumber.ord.ToType) := Cichon.hull (u i)
  have high (i n) : max ((e i).val n) n < f i n :=
    (above i n).trans_le (Cichon.le_hull (u i) le_rfl)
  refine ⟨f,fun _ _ _ h => max_le_max h
    (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))),?_,?_⟩
  · intro i j lt
    obtain ⟨k,tail⟩ := strict lt
    apply (finite_Iic (f i k)).subset
    intro n bad
    by_contra late
    have past : f i k < n := lt_of_not_ge late
    have up : n < f j n := (le_max_right _ _).trans_lt (high j n)
    apply (show f j n ≤ f i n from bad).not_gt
    change max n ((Finset.range (n+1)).sup (u i)) < f j n
    refine max_lt up ((Finset.sup_lt_iff (bot_le.trans_lt up)).mpr ?_)
    intro m hm
    by_cases h : k ≤ m
    · exact (tail m h).trans_le (Cichon.le_hull (u j)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
    exact (Cichon.le_hull (u i) (le_of_not_ge h)).trans_lt (past.trans up)
  · intro g
    obtain ⟨v,hv,miss⟩ : ∃ v ∈ F, ¬ EventuallyLE v g := by
      by_contra! bound
      exact unbounded ⟨g,bound⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
    refine ⟨i,fun fin => miss ?_⟩
    obtain ⟨b,hb⟩ := fin.bddAbove
    refine ⟨b+1,fun n hn => ?_⟩
    have h := high i n
    rw [hi] at h
    have small : f i n ≤ g n :=
      le_of_not_gt fun t => (Nat.not_succ_le_self b) (hn.trans (hb t))
    exact (le_max_left _ _).trans (h.le.trans small)

end InfinitaryCombinatorics.Invariants
