import InfinitaryCombinatorics.MAD.BlockWidth
import InfinitaryCombinatorics.MAD.BlockAssembly

/-!
# Unbounded image widths under a Katětov map

If all image blocks had uniformly bounded size, one could assemble a
small set of values whose inverse image has arbitrarily large width.
Only the family of blocks testing the values needs to be locally finite.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

theorem blockWidth_range_proper {C D : ℕ → Set ℕ}
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hd : ∀ n, (D n).Finite) (hp : (blockWidth D).IsProper)
    {f : ℕ → ℕ} (hf : KatetovMap (blockWidth C) (blockWidth D) f) :
    (blockWidth (fun i => f '' D i)).IsProper := by
  apply blockWidth_proper_iff.mpr
  intro k
  by_contra! bound
  let P (n : ℕ) (W : Set ℕ) :=
    W.encard ≤ (k : ENat) ∧ ∃ i, (n : ENat) < ((f ⁻¹' W) ∩ D i).encard
  have step (n : ℕ) (F : Set ℕ) (fin : F.Finite) :
      ∃ W : Set ℕ, W.Finite ∧ Disjoint W F ∧ P n W := by
    have small : (blockWidth C).Small (· ∈ F) := by
      obtain ⟨l,hl'⟩ := fin.exists_encard_eq_coe
      refine ⟨l,fun j => ?_⟩
      change (F ∩ C j).encard ≤ (l : ENat)
      exact (encard_le_encard inter_subset_left).trans hl'.le
    -- Removing the preimage of finitely many forbidden values leaves
    -- unbounded width, since that preimage is small by the map hypothesis.
    have wide : ∃ i, (n : ENat) < ((f ⁻¹' F)ᶜ ∩ D i).encard := by
      by_contra! h
      have rest : (blockWidth D).Small (· ∈ (f ⁻¹' F)ᶜ) := ⟨n,h⟩
      apply hp
      apply (blockWidth D).subset_small ((blockWidth D).union_small (hf F small) rest)
      exact fun x _ => em (f x ∈ F)
    obtain ⟨i,hi⟩ := wide
    refine ⟨(f '' D i) \ F,((hd i).image f).subset sdiff_subset,
      disjoint_left.mpr (fun _ h => h.2),(encard_le_encard sdiff_subset).trans (bound i),
      i,hi.trans_le (encard_le_encard ?_)⟩
    exact fun _ h => ⟨⟨mem_image_of_mem f h.2,h.1⟩,h.2⟩
  obtain ⟨S,good,sep⟩ := assemble_blocks hc hl P step
  have small : (blockWidth C).Small (· ∈ ⋃ j, S j) := by
    refine ⟨k,fun n => ?_⟩
    obtain ⟨i,sub⟩ := sep n
    exact (encard_le_encard sub).trans (good i).1
  obtain ⟨n,hn⟩ := hf (⋃ j, S j) small
  obtain ⟨i,hi⟩ := (good n).2
  have sub : (f ⁻¹' S n) ∩ D i ⊆ (f ⁻¹' ⋃ j, S j) ∩ D i :=
    fun _ h => ⟨mem_iUnion.mpr ⟨n,h.1⟩,h.2⟩
  exact hi.not_ge ((encard_le_encard sub).trans (hn i))

end InfinitaryCombinatorics.MADTheory
