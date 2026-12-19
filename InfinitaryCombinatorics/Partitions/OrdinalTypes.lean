import InfinitaryCombinatorics.Foundations.OrdinalLadders
import InfinitaryCombinatorics.Partitions.DisjointType

/-! Type guessing and the distinction between bounded width and depth. -/

namespace InfinitaryCombinatorics
open Set
universe u

/-- The actual type-guessing conclusion, with positive widths `width k + 1`. -/
def TypeGuessing {κ : Ordinal.{u}} (C : CSequence κ) (width : ℕ → ℕ)
    (t : ∀ k, DisjointType (width k + 1)) : Prop :=
  ∀ f : LimitBelow κ → ℕ, ∃ α β : LimitBelow κ, ∃ k,
    α.val < β.val ∧ f α = k ∧ f β = k ∧
      ((t k).Realizes ((C α).initialSegment (width k + 1)) ((C β).initialSegment (width k + 1)) ∨
       (t k).swap.Realizes ((C α).initialSegment (width k + 1)) ((C β).initialSegment (width k + 1)))

def BoundedTypeDepth (width : ℕ → ℕ) (t : ∀ k, DisjointType (width k + 1)) : Prop :=
  ∃ d : ℕ, ∀ k, (t k).depth ≤ d

def BoundedTypeWidth (width : ℕ → ℕ) : Prop := ∃ n, ∀ k, width k + 1 ≤ n

theorem boundedDepth_of_boundedWidth {width : ℕ → ℕ}
    (t : ∀ k, DisjointType (width k + 1)) (h : BoundedTypeWidth width) :
    BoundedTypeDepth width t := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun k => (Nat.le_of_lt (t k).depth_spec.choose).trans (hn k)⟩

/-- A checked example separates bounded depth from bounded width. -/
theorem exists_boundedDepth_unboundedWidth :
    ∃ (width : ℕ → ℕ) (t : ∀ k, DisjointType (width k + 1)),
      BoundedTypeDepth width t ∧ ¬ BoundedTypeWidth width := by
  refine ⟨id, fun k => DisjointType.separated (k + 1), ?_, ?_⟩
  · exact ⟨0, fun k => by simp [DisjointType.separated_depth]⟩
  · rintro ⟨n, hn⟩
    have h := hn n
    change n + 1 ≤ n at h
    omega

end InfinitaryCombinatorics
