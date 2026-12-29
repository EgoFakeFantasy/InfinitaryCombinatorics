import InfinitaryCombinatorics.MAD.BlockRows
import InfinitaryCombinatorics.MAD.Escape
import InfinitaryCombinatorics.MAD.SplitCofinality

/-!
# Almost disjoint tests on rows

Below 𝔞, a family with pairwise finite intersections either covers
almost all rows by finitely many members or leaves an infinite
orthogonal set. Below 𝔰, one thinning decides every width threshold.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set Cardinal

/-- Finite members need not be removed from the hypotheses. -/
theorem small_ad_rows {D : Set ℕ} {𝓑 : Set (Set ℕ)}
    (sub : ∀ B ∈ 𝓑, B ⊆ D)
    (ad : ∀ B ∈ 𝓑, ∀ E ∈ 𝓑, B ≠ E → (B ∩ E).Finite)
    (size : #𝓑 < almostDisjointnessNumber) :
    (∃ E ⊆ D, E.Infinite ∧ ∀ B ∈ 𝓑, (E ∩ B).Finite) ∨
      ∃ F ⊆ 𝓑, F.Finite ∧ (D \ ⋃₀ F).Finite := by
  let G := traces 𝓑 D
  have ha : ADFamily G := ⟨fun _ h => h.2.mono inter_subset_right,
    fun B hb E he => ad B hb.1 E he.1⟩
  by_cases small : InIdeal G D
  · obtain ⟨F,fin,inc,cov⟩ := small
    refine Or.inr ⟨F,fun _ h => (inc h).1,fin,?_⟩
    rw [sUnion_eq_biUnion]
    exact cov
  have few : #(traces G D) < almostDisjointnessNumber :=
    (mk_le_mk_of_subset (show traces G D ⊆ 𝓑 from fun _ h => h.1.1)).trans_lt size
  obtain ⟨E,inc,inf,orth⟩ := escape_of_small_traces ha small few
  refine Or.inl ⟨E,inc,inf,fun B hb => ?_⟩
  by_cases hi : B.Infinite
  · exact orth B ⟨hb,hi.mono (subset_inter (sub B hb) Subset.rfl)⟩
  exact (not_infinite.mp hi).subset inter_subset_right

/-- If a threshold is met infinitely often on the unsplit rows, it is
met cofinitely often. The finitely many exceptions then give a bound
valid on the entire selected set. -/
theorem stabilize_rows {C : ℕ → Set ℕ} {Y D : Set ℕ} {A : Set (Set ℕ)}
    (size : #A < R0.splittingNumber) (inf : D.Infinite) :
    ∃ E ⊆ D, E.Infinite ∧ ∀ a ∈ A, grows C (Y ∩ a) E ∨
      ∃ r : ℕ, ∀ n ∈ E, (Y ∩ a ∩ C n).ncard ≤ r := by
  let width (a : Set ℕ) (n : ℕ) := (Y ∩ a ∩ C n).ncard
  let test (p : A × ℕ) := {n | width p.1.val n ≤ p.2}
  have few : #(range test) < R0.splittingNumber := by
    apply mk_range_le.trans_lt
    rw [mk_prod,lift_id,lift_id,mk_nat]
    exact Cardinal.mul_lt_of_lt aleph0_lt_splittingNumber.le size aleph0_lt_splittingNumber
  obtain ⟨E,inc,hi,free⟩ := thin_tests inf few
  refine ⟨E,inc,hi,fun a ha => ?_⟩
  by_cases hg : grows C (Y ∩ a) E
  · exact Or.inl hg
  right
  obtain ⟨r,hr⟩ := not_forall.mp hg
  let p : A × ℕ := (⟨a,ha⟩,r)
  have hit : (E ∩ test p).Infinite := hr
  have fin : (E \ test p).Finite :=
    not_infinite.mp fun h => free _ (mem_range_self p) ⟨hit,h⟩
  obtain ⟨m,upper⟩ := (fin.image (width a)).bddAbove
  refine ⟨max r m,fun n hn => ?_⟩
  by_cases h : n ∈ test p
  · exact (show width a n ≤ r from h).trans (le_max_left _ _)
  exact (upper (mem_image_of_mem (width a) (show n ∈ E \ test p from ⟨hn,h⟩))).trans
    (le_max_right _ _)

end InfinitaryCombinatorics.MADTheory.BlockRows
