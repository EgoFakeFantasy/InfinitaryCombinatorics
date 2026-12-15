import InfinitaryCombinatorics.Forcing.PMadInNames

/-!
# Avoiding all names for Katětov maps

BGHR, §4.2, Corollary 33(1). The function name can be mixed. A positive
ground set whose image is included in a set small in the new ideal
suffices to refute it. Countable closure, not a cardinal preservation
claim, makes these ground tests exhaustive.
-/

namespace InfinitaryCombinatorics.Forcing.PMadIn
open Set MADTheory SetIdeal

variable {I J : SetIdeal ℕ}

/-- The Boolean value of having a positive subdomain that is mapped into
one small set.  In particular there is no omission of the finite error. -/
noncomputable def fails (I : SetIdeal ℕ) (v : ℕ → ℕ → Algebra J) : Algebra J :=
  ⨆ b : Set ℕ, small J b ⊓
    ⨆ s : {s : Set ℕ // Positive I s}, ⨅ n ∈ s.val, ⨆ m ∈ b, v n m

theorem every_name (hi : Admissible I) (h : AllTracesWeakP I) (bad : ¬ Katetov J I)
    {v : ℕ → ℕ → Algebra J} (hv : PartitionName v) : fails I v = ⊤ := by
  refine top_unique (resolve fun p _ => ?_)
  obtain ⟨q,l,f,dec⟩ := (closed J).decides hv p
  obtain ⟨r,k,b,sm,hb⟩ := dense_break hi h bad q f
  refine ⟨r,k.trans l,le_iSup_of_le b (le_inf (small_le sm) ?_)⟩
  refine le_iSup_of_le ⟨f ⁻¹' b,hb⟩ (le_iInf fun n => le_iInf fun hn => ?_)
  exact le_iSup_of_le (f n) (le_iSup_of_le hn ((cone_mono k).trans (dec n)))

/-- Prescribed countably infinite seed; the forcing statement holds
below this and all other conditions. -/
theorem generic_avoid (ht : Tall J) (hi : Admissible I) (h : NowhereSS I)
    (bad : ¬ Katetov J I) {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (hs : SmallFamily J A) (hc : A.Countable) :
    (∃ p : Condition J, p.val.fam = A) ∧ GenericMAD J ∧
      ∀ v : ℕ → ℕ → Algebra J, PartitionName v → fails I v = ⊤ :=
  ⟨⟨⟨⟨_,ha,hc⟩,hs⟩,rfl⟩,generic_mad ht,fun _ hv => every_name hi h.traces bad hv⟩

/-- For a proper tall ideal containing Fin the order is nonempty even
before any seed is specified. -/
theorem generic_exists (hj : Admissible J) (ht : Tall J) (hi : Admissible I)
    (h : NowhereSS I) (bad : ¬ Katetov J I) :
    Nonempty (Condition J) ∧ GenericMAD J ∧
      ∀ v : ℕ → ℕ → Algebra J, PartitionName v → fails I v = ⊤ := by
  obtain ⟨p,_⟩ := seed (A := ∅) hj ht ⟨by simp,by simp⟩ (by simp [SmallFamily]) (countable_empty)
  exact ⟨⟨p⟩,generic_mad ht,fun _ hv => every_name hi h.traces bad hv⟩

end InfinitaryCombinatorics.Forcing.PMadIn
