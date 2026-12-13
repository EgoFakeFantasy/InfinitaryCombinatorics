import InfinitaryCombinatorics.MAD.NodeEscape

/-! Complete separability from s ≤ a. A countable initial family may
be prescribed. The first splitting coordinate and all preceding
orientations determine a node, so no extra label type is needed. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

variable {X : SIndex → Set ℕ}


theorem completely_separable_extension_of_s_le_a
    (hsa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ M, A ⊆ M ∧ CompletelySeparable M := by
  obtain ⟨X,hx⟩ := positive_splitters
  let P (s : Set ℕ) (D : Set (Set ℕ)) := ¬ InIdeal D s → ∃ a ∈ D, a ⊆ s
  let R := DistinctNodes X A
  have step (s : Set ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (hr : B.Pairwise R) (hs : #B < 𝔠) :
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧
        ∀ D, insert b B ⊆ D → P s D := by
    by_cases hj : InIdeal B s
    · obtain ⟨b,hb'⟩ := hb.1.nonempty
      refine ⟨b,?_,fun _ he h' => (h' (ideal_grow ((subset_insert _ _).trans he) hj)).elim⟩
      rw [insert_eq_of_mem hb']
      exact ⟨hb.2,hr⟩
    obtain ⟨b,hbs,hi,ho,hn⟩ := node_escape hc hx hb.2 hs hr hj hsa
    refine ⟨b,⟨ad_insert_orthogonal hb.2 hi ho,?_⟩,
      fun _ he _ => ⟨b,he (mem_insert _ _),hbs⟩⟩
    intro x h y k ne
    rcases mem_insert_iff.mp h with rfl | hxB
    · exact Or.inr (Or.inr (hn _ ((mem_insert_iff.mp k).resolve_left ne.symm)))
    rcases mem_insert_iff.mp k with rfl | k
    · exact Or.inr (Or.inr fun e => hn _ hxB e.symm)
    exact hr hxB k ne
  obtain ⟨M,he,hm,_,hp⟩ := run_ad_pair (by simp only [mk_set,mk_nat,two_power_aleph0,le_refl])
    P ha ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum) R
    (fun _ h _ _ _ => Or.inl h) step
  exact ⟨M,he,hm,hp⟩

theorem completely_separable_of_s_le_a (hsa : R0.splittingNumber ≤ almostDisjointnessNumber) :
    ∃ M, CompletelySeparable M ∧ MAD M := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨M,_,hm⟩ := completely_separable_extension_of_s_le_a hsa ha hc
  exact ⟨M,hm,hm.mad⟩

theorem completely_separable_of_s_eq_aleph_one (h : R0.splittingNumber = ℵ₁) :
    ∃ M, CompletelySeparable M ∧ MAD M :=
  completely_separable_of_s_le_a (h.le.trans (almostDisjointness_bounds.1.trans
    boundingNumber_le_almostDisjointnessNumber))

end InfinitaryCombinatorics.MADTheory
