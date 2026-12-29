import InfinitaryCombinatorics.MAD.BlockPresentation
import InfinitaryCombinatorics.MAD.BlockMaximality
import InfinitaryCombinatorics.MAD.ArbitraryWidth

/-!
# Bounded width with a separate allowance on each block

A common multiplier bounds all occupancies, relative to a prescribed
integer weight. The unweighted ideal is recovered at unit weights.
The closed-cover argument permits arbitrary overlaps and infinite blocks.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

/-- The weights set the unit of occupancy independently on each block. -/
def weightedWidth (C : ℕ → Set ℕ) (h : ℕ → ℕ) : SetIdeal ℕ where
  Small S := ∃ k : ℕ, ∀ n : ℕ, ({i | S i} ∩ C n).encard ≤ ((k * h n : ℕ) : ENat)
  empty_small := ⟨0,fun _ => by simp⟩
  subset_small := by
    rintro S T ⟨k,hk⟩ ht
    exact ⟨k,fun n => (encard_le_encard (inter_subset_inter
      (show {i | T i} ⊆ {i | S i} from fun i hi => ht i hi) Subset.rfl)).trans (hk n)⟩
  union_small := by
    rintro S T ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l,fun n => ?_⟩
    change (({i | S i} ∪ {i | T i}) ∩ C n).encard ≤ _
    rw [union_inter_distrib_right,add_mul,Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (hk n) (hl n))

variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

@[simp] theorem weightedWidth_one (C : ℕ → Set ℕ) :
    weightedWidth C (fun _ => 1) = blockWidth C := by
  apply PcfProject.Ideal.ext
  intro p
  simp [weightedWidth,blockWidth]

namespace weightedWidth

theorem presentation (fin : ∀ n, (C n).Finite) (loc : ∀ i, {n | i ∈ C n}.Finite) :
    BlockPresentation (weightedWidth C h) C
      (fun r n s => s.encard ≤ ((r * h n : ℕ) : ENat)) :=
  ⟨fin,loc,fun sub b => (encard_le_encard sub).trans b,
    fun le b => b.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ le)),fun _ => Iff.rfl⟩

theorem of_width (pos : ∀ n, 0 < h n) {s : Set ℕ} (sm : (blockWidth C).Small (· ∈ s)) :
    (weightedWidth C h).Small (· ∈ s) := by
  obtain ⟨r,b⟩ := sm
  exact ⟨r,fun n => (b n).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pos n)))⟩

theorem admissible (pos : ∀ n, 0 < h n) (ok : (weightedWidth C h).IsProper) :
    Admissible (weightedWidth C h) := by
  refine ⟨ok,fun i => of_width pos (s := {i}) ⟨1,fun n => ?_⟩⟩
  simpa using encard_le_encard (show {i} ∩ C n ⊆ ({i} : Set ℕ) from inter_subset_left)

theorem tall (fin : ∀ n, (C n).Finite) (loc : ∀ i, {n | i ∈ C n}.Finite)
    (pos : ∀ n, 0 < h n) : Tall (weightedWidth C h) := by
  intro X inf
  obtain ⟨s,sub,many,sm⟩ := MADTheory.blockWidth_tall fin loc X inf
  exact ⟨s,sub,many,of_width pos sm⟩

theorem small_iff (fin : ∀ n, (C n).Finite) (s : Set ℕ) :
    (weightedWidth C h).Small (· ∈ s) ↔ ∃ r : ℕ, ∀ n, (s ∩ C n).ncard ≤ r * h n := by
  refine exists_congr fun r => forall_congr' fun n => ?_
  change (s ∩ C n).encard ≤ _ ↔ _
  rw [← ((fin n).subset (show s ∩ C n ⊆ C n from inter_subset_right)).cast_ncard_eq,Nat.cast_le]

theorem positive_iff (fin : ∀ n, (C n).Finite) (s : Set ℕ) :
    Positive (weightedWidth C h) s ↔ ∀ r : ℕ, ∃ n, r * h n < (s ∩ C n).ncard := by
  rw [Positive,small_iff fin]
  push Not
  rfl

/-- No finiteness or disjointness is needed for the closed cover. -/
theorem fsigma (C : ℕ → Set ℕ) (h : ℕ → ℕ) : FSigma (weightedWidth C h) := by
  let B (m n : ℕ) := widthTruncations (fun _ => C m) n
  let D (r m n : ℕ) := {x : ℕ → Bool |
    ({i | x i = true} ∩ B m n).encard ≤ ((r * h m : ℕ) : ENat)}
  refine ⟨fun r => ⋂ m, ⋂ n, D r m n,fun r =>
    isClosed_iInter fun m => isClosed_iInter fun n => ?_,?_⟩
  · exact closed_finite_test (fun x : ℕ → Bool => {i | x i = true})
      (fun i => (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (A := fun _ : ℕ => Bool) i))
      (widthTruncations_finite (fun _ => C m) n)
      (B := fun s => s.encard ≤ ((r * h m : ℕ) : ENat))
      (fun sub b => (encard_le_encard sub).trans b)
  ext x
  simp only [mem_iUnion,mem_iInter]
  refine exists_congr fun r => forall_congr' fun m => ?_
  exact ⟨fun b => (widthTruncations_bound_iff (fun _ => C m) {i | x i = true}
    (r * h m)).mpr fun _ => b,fun b =>
      (widthTruncations_bound_iff (fun _ => C m) {i | x i = true} (r * h m)).mp b m⟩

end weightedWidth
end InfinitaryCombinatorics.SetIdeal
