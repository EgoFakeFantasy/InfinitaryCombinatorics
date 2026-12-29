import InfinitaryCombinatorics.MAD.PastedRows
import InfinitaryCombinatorics.MAD.WeightRegion

/-!
# Two fixed maximal families for the entire weighted spectrum

A single layer of the larger allowance suffices on each side. The
smaller allowance sees unbounded relative width even after restricting
that layer to an arbitrary infinite set of rows.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter Cardinal MADTheory

/-- A layer positive for the first width on every infinite set of rows,
yet small for the second width on the full domain. -/
theorem small_layer_on_rows {C : ℕ → Set ℕ} {h g : ℕ → ℕ}
    (hc : ∀ n, (C n).Finite) (dis : Pairwise fun i j => Disjoint (C i) (C j))
    (room : ∀ k : ℕ, ∀ᶠ n in atTop, k * h n < min (g n) (C n).ncard) :
    ∃ S : Set ℕ, (weightedWidth C g).Small (· ∈ S) ∧
      ∀ d : Set ℕ, d.Infinite → Positive (weightedWidth C h) (S ∩ ⋃ n ∈ d, C n) := by
  obtain ⟨S,small,cap⟩ := layer hc dis g 1
  refine ⟨S,small,fun d inf => (positive_iff hc _).mpr fun k => ?_⟩
  obtain ⟨N,late⟩ := eventually_atTop.1 (room k)
  obtain ⟨n,nd,lt⟩ := inf.exists_gt N
  have sub : S ∩ C n ⊆ (S ∩ ⋃ i ∈ d, C i) ∩ C n :=
    fun _ hx => ⟨⟨hx.1,mem_iUnion₂.mpr ⟨n,nd,hx.2⟩⟩,hx.2⟩
  refine ⟨n,lt_of_lt_of_le ?_ (ncard_le_ncard sub ((hc n).subset inter_subset_right))⟩
  rw [cap,one_mul]
  exact late n lt.le

namespace Spectrum

theorem scaled_layer (s : Set ℕ) (b : ℕ → ℕ) (lim : Tendsto b atTop atTop) :
    ∃ S : Set ℕ, (weightedWidth rows (fun n => b n * allowance s n)).Small (· ∈ S) ∧
      ∀ d : Set ℕ, d.Infinite → Positive (ideal s) (S ∩ ⋃ n ∈ d, rows n) := by
  apply small_layer_on_rows (h := allowance s) (g := fun n => b n * allowance s n) fin dis
  intro k
  refine ((lim.eventually (eventually_gt_atTop k)).and (eventually_gt_atTop k)).mono ?_
  rintro n ⟨kb,kn⟩
  rw [len]
  exact lt_min (Nat.mul_lt_mul_of_pos_right kb (pos s n))
    ((Nat.mul_lt_mul_of_pos_right (kn.trans_le (scale_mono.id_le n)) (pos s n)).trans_le
      (Nat.mul_le_mul_left _ (upper s n)))

/-- The pair is chosen before the code. All pasted families have size
continuum, including the two constant choices of side. -/
theorem exists_pasted_families :
    ∃ A B, MaximalMod (ideal ∅) A ∧ MaximalMod (ideal univ) B ∧
      SmallFamily middle A ∧ SmallFamily ceilingWidth B ∧
      ∀ s : Set ℕ, #(pasteMod (ideal ∅) (ideal univ) A B (region s)) = 𝔠 := by
  obtain ⟨S,ls,lp⟩ := scaled_layer ∅ bump bump_lim
  obtain ⟨T,rs,rp⟩ := scaled_layer univ (fun n => n+1)
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  obtain ⟨A,B,ma,mb,sa,sb,size⟩ := dense_low.exists_pasted_continuum dense_high
    (properties ∅).1 (properties univ).1 fin dis (S := S) (T := T) ls rs lp rp
  refine ⟨A,B,ma,mb,sa,sb,fun s => size (region s) fun n => ?_⟩
  by_cases m : n ∈ s
  · exact Or.inr fun _ hx hu => (mem_region hx).mp hu m
  exact Or.inl fun _ hx => (mem_region hx).mpr m

end Spectrum
end InfinitaryCombinatorics.SetIdeal.weightedWidth
