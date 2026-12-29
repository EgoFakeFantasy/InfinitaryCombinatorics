import InfinitaryCombinatorics.MAD.BlockSpectrumSeparation
import InfinitaryCombinatorics.MAD.BlockWidthEmbedding
import InfinitaryCombinatorics.MAD.ModuloKatetov

/-!
# Recognizing maximality by Katětov strictness

For disjoint finite blocks of unbounded size, any positive
set admits an injective pullback of the width ideal. Consequently,
failure of maximality gives even a bijective reduction back to the base.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {C : ℕ → Set ℕ} {A : Set (Set ℕ)}

theorem locallyFinite_of_disjoint (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (x : ℕ) : {n | x ∈ C n}.Finite := by
  apply Set.Subsingleton.finite
  intro m hm n hn
  exact Classical.byContradiction fun ne => disjoint_left.mp (disj ne) hm hn

theorem blockWidth_tall (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite) :
    Tall (blockWidth C) := by
  intro X inf
  let P (k : ℕ) (s : Set ℕ) := ∃ x ∈ X, k < x ∧ s = {x}
  have step (k : ℕ) (F : Set ℕ) (fin : F.Finite) :
      ∃ s : Set ℕ, s.Finite ∧ Disjoint s F ∧ P k s := by
    obtain ⟨x,hx,gt⟩ := (inf.sdiff fin).exists_gt k
    exact ⟨{x},finite_singleton _,disjoint_singleton_left.mpr hx.2,x,hx.1,gt,rfl⟩
  obtain ⟨S,hS,sep⟩ := assemble_blocks hc hl P step
  refine ⟨⋃ k, S k,iUnion_subset fun i => ?_,?_,1,fun n => ?_⟩
  · obtain ⟨x,hx,_,eq⟩ := hS i
    rw [eq]
    exact singleton_subset_iff.mpr hx
  · apply infinite_of_forall_exists_gt
    intro k
    obtain ⟨x,_,gt,eq⟩ := hS k
    exact ⟨x,mem_iUnion.mpr ⟨k,eq.symm ▸ mem_singleton x⟩,gt⟩
  obtain ⟨i,sub⟩ := sep n
  obtain ⟨x,_,_,eq⟩ := hS i
  exact (encard_le_encard sub).trans (by simp [eq])

theorem ADMod.copyBelow_of_not_maximal_width (ha : ADMod (blockWidth C) A)
    (hc : ∀ n, (C n).Finite) (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (miss : ¬ MaximalMod (blockWidth C) A) :
    CopyBelow (generatedMod (blockWidth C) A) (blockWidth C) := by
  have ex : ∃ Y, Positive (blockWidth C) Y ∧
      ∀ a ∈ A, (blockWidth C).Small (· ∈ (Y ∩ a : Set ℕ)) := by
    by_contra! no
    apply miss
    exact ⟨ha,fun s pos => no s pos⟩
  obtain ⟨Y,pos,orth⟩ := ex
  obtain ⟨e,into,pull⟩ := blockWidth_embedding hc disj pos
  have m : KatetovMap (generatedMod (blockWidth C) A) (blockWidth C) e := by
    apply katetovMap_from_generatedMod_iff.mpr
    refine ⟨pull,fun a mem => ?_⟩
    exact (blockWidth C).subset_small (pull _ (orth _ mem)) fun i mi => ⟨into i,mi⟩
  obtain ⟨S,_,inf,small⟩ := blockWidth_tall hc (locallyFinite_of_disjoint disj) univ infinite_univ
  exact m.copyBelow e.injective small inf

theorem ADMod.maximalMod_iff_not_katetov_width (ha : ADMod (blockWidth C) A)
    (hc : ∀ n, (C n).Finite) (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hp : (blockWidth C).IsProper) :
    MaximalMod (blockWidth C) A ↔
      ¬ Katetov (generatedMod (blockWidth C) A) (blockWidth C) := by
  refine ⟨fun hm => hm.not_katetov_blockWidth hc (locallyFinite_of_disjoint disj) hc hp,?_⟩
  intro no
  by_contra miss
  exact no (ha.copyBelow_of_not_maximal_width hc disj miss).kb.katetov

end InfinitaryCombinatorics.MADTheory
