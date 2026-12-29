import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.Filters.Classes

/-!
# Countably many colors below the reaping number

Repeatedly split the remaining parts of the given infinite sets. The
color classes are disjoint by construction. Points left over after all
the splits may be given any color.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal
variable {I : Type}

theorem split_below_reaping (size : #I < reapingNumber)
    (Y : I → Set ℕ) (inf : ∀ i, (Y i).Infinite) :
    ∃ S : Set ℕ, ∀ i, R0.Splits S (Y i) := by
  by_contra none
  have bad : Unreaped (range Y) := by
    refine ⟨forall_mem_range.mpr inf,fun S => ?_⟩
    by_contra miss
    exact none ⟨S,fun i => by_contradiction fun h => miss ⟨_,mem_range_self i,h⟩⟩
  exact size.not_ge ((minimumSize_le bad).trans mk_range_le)

/-- Iterate a binary split inside the positive remainder. -/
theorem color_classes_of_splitting (P : Set ℕ → Prop)
    (up : ∀ X Y, X ⊆ Y → P X → P Y) (start : P univ)
    (split : ∀ X, P X → ∃ S, P (X ∩ S) ∧ P (X \ S)) :
    ∃ c : ℕ → ℕ, ∀ n, P (c ⁻¹' {n}) := by
  classical
  let R := {X : Set ℕ | P X}
  choose S cut using fun X : R => split X.val X.property
  let nextSet (X : R) : R := ⟨X.val \ S X,(cut X).2⟩
  let rest : ℕ → R := Nat.rec (motive := fun _ => R)
    ⟨univ,start⟩ (fun _ X => nextSet X)
  let cell (n : ℕ) := (rest n).val ∩ S (rest n)
  have dec : Antitone (fun n => (rest n).val) :=
    antitone_nat_of_succ_le fun _ => sdiff_subset
  have ordered {x i j : ℕ} (hi : x ∈ cell i) (hj : x ∈ cell j) : ¬ i < j := by
    intro lt
    have mem : x ∈ (rest (i+1)).val := dec (Nat.succ_le_of_lt lt) hj.1
    change x ∈ (rest i).val \ S (rest i) at mem
    exact mem.2 hi.2
  let c (x : ℕ) := if h : ∃ n, x ∈ cell n then h.choose else 0
  have read {x n : ℕ} (hx : x ∈ cell n) : c x = n := by
    have ex : ∃ i, x ∈ cell i := ⟨n,hx⟩
    rw [show c x = ex.choose from dite_eq_left ex]
    exact le_antisymm (le_of_not_gt (ordered hx ex.choose_spec))
      (le_of_not_gt (ordered ex.choose_spec hx))
  exact ⟨c,fun n => up (cell n) _ (fun _ hx => read hx) (cut (rest n)).1⟩

/-- The same coloring works for all indices, including repeated inputs. -/
theorem colors_below_reaping (size : #I < reapingNumber)
    (Y : I → Set ℕ) (inf : ∀ i, (Y i).Infinite) :
    ∃ c : ℕ → ℕ, ∀ i n, (Y i ∩ c ⁻¹' {n}).Infinite := by
  let P (X : Set ℕ) := ∀ i, (Y i ∩ X).Infinite
  have split (X) (pos : P X) : ∃ S, P (X ∩ S) ∧ P (X \ S) := by
    obtain ⟨S,cut⟩ := split_below_reaping size (fun i => Y i ∩ X) pos
    refine ⟨S,fun i => ?_,fun i => ?_⟩
    · rw [← inter_assoc]
      exact (cut i).1
    · exact (cut i).2.mono (show (Y i ∩ X) \ S ⊆ Y i ∩ (X \ S) from
        fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  obtain ⟨c,hc⟩ := color_classes_of_splitting P
    (fun _ _ sub pos i => (pos i).mono (inter_subset_inter (Subset.rfl : Y i ⊆ Y i) sub))
    (fun i => by simpa using inf i) split
  exact ⟨c,fun i n => hc n i⟩

end InfinitaryCombinatorics.Invariants

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants
variable {I : Type}

/-- On a witness to non-tallness every infinite subset is positive.
No definability hypothesis on the ideals is needed. -/
theorem common_partition_of_not_tall (J : I → SetIdeal ℕ)
    (size : #I < reapingNumber) (nt : ∀ i, ¬ Tall (J i)) :
    ∃ c : ℕ → ℕ, ∀ i n, Positive (J i) (c ⁻¹' {n}) := by
  have witness (i : I) : ∃ Y : Set ℕ, Y.Infinite ∧
      ∀ Z ⊆ Y, Z.Infinite → Positive (J i) Z := by
    by_contra fail
    apply nt i
    intro Y hy
    by_contra miss
    exact fail ⟨Y,hy,fun Z sub hz small => miss ⟨Z,sub,hz,small⟩⟩
  choose Y inf keep using witness
  obtain ⟨c,hit⟩ := colors_below_reaping size Y inf
  exact ⟨c,fun i n hs => keep i _ inter_subset_left (hit i n)
    ((J i).subset_small hs fun _ h => h.2)⟩

end InfinitaryCombinatorics.SetIdeal
