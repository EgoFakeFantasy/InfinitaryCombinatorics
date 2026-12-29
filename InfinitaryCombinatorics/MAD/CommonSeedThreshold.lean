import InfinitaryCombinatorics.MAD.CommonPositivePartition
import InfinitaryCombinatorics.MAD.CalibreLocalization

/-!
# Common seeds and binary splitting for Fσ ideals

For fixed index type I, universal existence of a common seed is
equivalent to universal binary splitting. The conversion back to a
partition uses the splitting hypothesis on all positive restrictions.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

theorem Admissible.localize_positive {J : SetIdeal ℕ} (hj : Admissible J)
    {X : Set ℕ} (pos : Positive J X) : Admissible (J.localize (· ∈ X)) :=
  ⟨(J.localize_isProper_iff X.Mem).mpr pos,fun i => J.subset_small (hj.2 i) fun _ h => h.1⟩

end InfinitaryCombinatorics.SetIdeal

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

theorem common_partitions_iff_splits (I : Type) :
    (∀ J : I → SetIdeal ℕ, (∀ i, Admissible (J i)) → (∀ i, FSigma (J i)) →
      ∃ c : ℕ → ℕ, ∀ i n, Positive (J i) (c ⁻¹' {n})) ↔
    (∀ J : I → SetIdeal ℕ, (∀ i, Admissible (J i)) → (∀ i, FSigma (J i)) →
      ∃ S : Set ℕ, ∀ i, Positive (J i) S ∧ Positive (J i) Sᶜ) := by
  constructor
  · intro part J ad fs
    obtain ⟨B,_,hb,live⟩ := common_seed_of_partition ad (part J ad fs)
    exact split_of_two_common_members hb.1.nontrivial live
  intro all J ad fs
  let P (X : Set ℕ) := ∀ i, Positive (J i) X
  have split (X) (pos : P X) : ∃ S, P (X ∩ S) ∧ P (X \ S) := by
    obtain ⟨S,hit⟩ := all (fun i => (J i).localize (· ∈ X))
      (fun i => (ad i).localize_positive (pos i)) (fun i => (fs i).localize X)
    exact ⟨S,fun i small => (hit i).1 ((J i).subset_small small fun _ h => ⟨h.2,h.1⟩),
      fun i small => (hit i).2 ((J i).subset_small small fun _ h => ⟨h.2,h.1⟩)⟩
  obtain ⟨c,h⟩ := color_classes_of_splitting P
    (fun _ _ sub hx i small => hx i ((J i).subset_small small fun _ h => sub h))
    (fun i => (ad i).1) split
  exact ⟨c,fun i n => h n i⟩

theorem common_seeds_iff_splits (I : Type) :
    (∀ J : I → SetIdeal ℕ, (∀ i, Admissible (J i)) → (∀ i, FSigma (J i)) →
      ∃ B : Set (Set ℕ), B.Countable ∧ R0.AlmostDisjoint B ∧ ∀ i, ADMod (J i) B) ↔
    (∀ J : I → SetIdeal ℕ, (∀ i, Admissible (J i)) → (∀ i, FSigma (J i)) →
      ∃ S : Set ℕ, ∀ i, Positive (J i) S ∧ Positive (J i) Sᶜ) := by
  constructor
  · intro seed J ad fs
    obtain ⟨B,_,hb,live⟩ := seed J ad fs
    exact split_of_two_common_members hb.1.nontrivial live
  exact fun all J ad fs => common_seed_of_partition ad
    ((common_partitions_iff_splits I).mpr all J ad fs)

/-- Cardinalities of families with no common countably infinite ordinary
seed. The predicate P allows an extra restriction on the ideals. -/
def seedObstructions (P : SetIdeal ℕ → Prop) : Set Cardinal.{0} :=
  {κ | ∃ (I : Type) (J : I → SetIdeal ℕ), #I = κ ∧
    (∀ i, Admissible (J i) ∧ FSigma (J i) ∧ P (J i)) ∧
    ¬ ∃ B : Set (Set ℕ), B.Countable ∧ R0.AlmostDisjoint B ∧ ∀ i, ADMod (J i) B}

theorem reaping_mem_seedObstructions {P : SetIdeal ℕ → Prop}
    (incl : ∀ J, Admissible J → FSigma J → ¬ Tall J → P J) :
    reapingNumber ∈ seedObstructions P := by
  obtain ⟨I,J,card,good,miss⟩ := no_common_split_at_reaping
  refine ⟨I,J,card,fun i => ⟨(good i).1,(good i).2.1,
    incl _ (good i).1 (good i).2.1 (good i).2.2⟩,?_⟩
  rintro ⟨B,_,hb,live⟩
  exact miss (split_of_two_common_members hb.1.nontrivial live)

theorem seed_threshold_not_tall :
    IsLeast (seedObstructions (fun J => ¬ Tall J)) reapingNumber := by
  refine ⟨reaping_mem_seedObstructions (fun _ _ _ nt => nt),?_⟩
  rintro κ ⟨I,J,rfl,good,fail⟩
  exact le_of_not_gt fun lt => fail (common_seed_of_partition
    (fun i => (good i).1) (common_partition_of_not_tall J lt (fun i => (good i).2.2)))

theorem seed_threshold_bounds :
    min dominatingNumber reapingNumber ≤ sInf (seedObstructions (fun _ => True)) ∧
      sInf (seedObstructions (fun _ => True)) ≤ reapingNumber := by
  have hit : reapingNumber ∈ seedObstructions (fun _ => True) :=
    reaping_mem_seedObstructions (fun _ _ _ _ => trivial)
  refine ⟨le_csInf ⟨_,hit⟩ ?_,csInf_le' hit⟩
  rintro κ ⟨I,J,rfl,good,fail⟩
  exact le_of_not_gt fun lt => fail (common_fsigma_seed_of_lt J
    (lt_min_iff.mp lt).1 (lt_min_iff.mp lt).2 (fun i => (good i).1) (fun i => (good i).2.1))

theorem seed_threshold_of_reaping_le_dominating (le : reapingNumber ≤ dominatingNumber) :
    IsLeast (seedObstructions (fun _ => True)) reapingNumber := by
  refine ⟨reaping_mem_seedObstructions (fun _ _ _ _ => trivial),?_⟩
  intro κ h
  exact ((min_eq_right le).symm.trans_le seed_threshold_bounds.1).trans (csInf_le' h)

end InfinitaryCombinatorics.MADTheory
