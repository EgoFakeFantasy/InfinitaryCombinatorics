import InfinitaryCombinatorics.MAD.PositiveRows

/-!
# Finite covers and deletions on positive rows

Finitely many rows contribute only finitely many points. Thus a finite
cover modulo finitely many rows has a positive piece. Removing finitely
many generators from the point set also preserves positivity.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem positive_rows_infinite {A : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y D : Set ℕ}
    (hc : ∀ n, (C n).Finite)
    (pos : Positive (generatedMod (blockWidth C) A) (domain C Y D)) : D.Infinite := by
  intro hd
  have fin : (domain C Y D).Finite := (hd.biUnion fun n _ => hc n).subset inter_subset_right
  apply pos
  refine le_generatedMod (blockWidth C) A _ ⟨(domain C Y D).ncard,fun n => ?_⟩
  rw [fin.cast_ncard_eq]
  exact encard_le_encard inter_subset_left

theorem positive_rows_cover {α : Type} {F : Set α} {R : α → Set ℕ}
    {A : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y D : Set ℕ}
    (hc : ∀ n, (C n).Finite)
    (pos : Positive (generatedMod (blockWidth C) A) (domain C Y D))
    (hf : F.Finite) (cover : (D \ ⋃ e ∈ F, R e).Finite) :
    ∃ e ∈ F, Positive (generatedMod (blockWidth C) A) (domain C Y (R e)) := by
  by_contra none
  let J := generatedMod (blockWidth C) A
  have small := (J.finset_small_iff hf.toFinset (fun e x => x ∈ domain C Y (R e))).mpr
    (fun e he => Classical.byContradiction fun bad => none ⟨e,hf.mem_toFinset.mp he,bad⟩)
  refine (positive_rows_infinite (A := A) (Y := Y) (D := D \ ⋃ e ∈ F, R e) hc ?_) cover
  intro rest
  apply pos
  apply J.subset_small (J.union_small rest small)
  intro x hx
  obtain ⟨n,hd,hn⟩ := mem_iUnion₂.mp hx.2
  by_cases hit : n ∈ ⋃ e ∈ F, R e
  · obtain ⟨e,he,mem⟩ := mem_iUnion₂.mp hit
    exact Or.inr ⟨e,hf.mem_toFinset.mpr he,hx.1,mem_iUnion₂.mpr ⟨n,mem,hn⟩⟩
  exact Or.inl ⟨hx.1,mem_iUnion₂.mpr ⟨n,⟨hd,hit⟩,hn⟩⟩

theorem positive_rows_delete {A F : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y D : Set ℕ}
    (pos : Positive (generatedMod (blockWidth C) A) (domain C Y D))
    (hf : F.Finite) (sub : F ⊆ A) :
    Positive (generatedMod (blockWidth C) A) (domain C (Y \ ⋃₀ F) D) := by
  intro rest
  let J := generatedMod (blockWidth C) A
  have small := (J.finset_small_iff hf.toFinset (fun a x => x ∈ a)).mpr
    (fun a ha => generatedMod_mem (blockWidth C) (sub (hf.mem_toFinset.mp ha)))
  apply pos
  apply J.subset_small (J.union_small rest small)
  intro x hx
  by_cases hit : x ∈ ⋃₀ F
  · obtain ⟨a,ha,mem⟩ := hit
    exact Or.inr ⟨a,hf.mem_toFinset.mpr ha,mem⟩
  exact Or.inl ⟨⟨hx.1,hit⟩,hx.2⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
