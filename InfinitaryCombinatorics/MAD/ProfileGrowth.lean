import InfinitaryCombinatorics.MAD.ResidualProfiles
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Covering a profile by growing traces

Assign a block to every member of the family with maximum width there.
A bound on the winning width bounds every contribution, including the
residual part. Growth of the whole set then gives growth on each piece.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set

theorem profile_growth_cover {C : ℕ → Set ℕ} {Y E : Set ℕ} {F : Set (Set ℕ)}
    (hc : ∀ n, (C n).Finite) (grow : grows C Y E) (hf : F.Finite) (ne : F.Nonempty) :
    ∃ R : Set ℕ → Set ℕ,
      (∀ e ∈ F, R e ⊆ profile C Y E F ∧ grows C (Y ∩ e) (R e)) ∧
      profile C Y E F ⊆ ⋃ e ∈ F, R e := by
  classical
  let W (n : ℕ) (e : Set ℕ) := Y ∩ e ∩ C n
  let R (e : Set ℕ) := {n ∈ profile C Y E F | ∀ a ∈ F, (W n a).ncard ≤ (W n e).ncard}
  refine ⟨R,fun e he => ⟨fun _ h => h.1,?_⟩,?_⟩
  · intro r
    apply (grow (r + ∑ _a ∈ hf.toFinset, r)).subset
    rintro n ⟨⟨hn,top⟩,le⟩
    let U := ⋃ a ∈ hf.toFinset, W n a
    have inside : U ⊆ C n := iUnion₂_subset fun _ _ => inter_subset_right
    have cover : Y ∩ C n ⊆ ((Y \ ⋃₀ F) ∩ C n) ∪ U := by
      intro i hi
      by_cases m : i ∈ ⋃₀ F
      · obtain ⟨a,ha,t⟩ := m
        exact Or.inr (mem_iUnion₂.mpr ⟨a,hf.mem_toFinset.mpr ha,⟨hi.1,t⟩,hi.2⟩)
      · exact Or.inl ⟨⟨hi.1,m⟩,hi.2⟩
    have fin : (((Y \ ⋃₀ F) ∩ C n) ∪ U).Finite :=
      (hc n).subset (union_subset inter_subset_right inside)
    refine ⟨hn.1,(ncard_le_ncard cover fin).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add ((hn.2.2.1 e he).le.trans le) ?_))⟩
    exact (hf.toFinset.set_ncard_biUnion_le (W n)).trans
      (Finset.sum_le_sum fun a ha => (top a (hf.mem_toFinset.mp ha)).trans le)
  · intro n hn
    obtain ⟨e,he,top⟩ := Set.exists_max_image F (fun e => (W n e).ncard) hf ne
    exact mem_iUnion₂.mpr ⟨e,he,hn,top⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
