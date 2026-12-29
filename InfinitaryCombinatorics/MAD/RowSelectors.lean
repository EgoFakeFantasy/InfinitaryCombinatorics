import InfinitaryCombinatorics.MAD.ImageThinning

/-!
# Selecting representatives with distinct images

After thinning the rows, the image of a representative determines both
its row and its family index. Selecting one point in each nonempty
intersection therefore preserves all hits on the retained rows.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem select_distinct_rows {p : ℕ → ℕ} {C B : ℕ → Set ℕ} {Y D : Set ℕ}
    (hp : FiniteToOne p) (hc : ∀ n, (C n).Finite) (hl : ∀ x, {n | x ∈ C n}.Finite)
    (inf : D.Infinite) (sub : ∀ i, B i ⊆ Y)
    (orth : Pairwise (fun i j => Disjoint (p '' B i) (p '' B j)))
    (hit : ∀ i, {n ∈ D | ¬ (B i ∩ C n).Nonempty}.Finite) :
    ∃ W ⊆ Y, W.InjOn p ∧ ∃ E ⊆ D, E.Infinite ∧
      ∀ i, {n ∈ E | ¬ (B i ∩ (W ∩ C n)).Nonempty}.Finite := by
  obtain ⟨E,hd,many,rows⟩ := thin_block_images hp hc hl inf
  let point (i n : ℕ) (h : (B i ∩ C n).Nonempty) : ℕ := Classical.choose h
  have spec (i n : ℕ) (h : (B i ∩ C n).Nonempty) : point i n h ∈ B i ∩ C n :=
    Classical.choose_spec h
  let W := {x | ∃ i n : ℕ, n ∈ E ∧ ∃ h : (B i ∩ C n).Nonempty, point i n h = x}
  refine ⟨W,?_,?_,E,hd,many,?_⟩
  · rintro _ ⟨i,n,_,h,rfl⟩
    exact sub i (spec i n h).1
  · rintro _ ⟨i,n,hn,h,rfl⟩ _ ⟨j,m,hm,g,rfl⟩ eq
    have col : i = j := by
      by_contra ne
      exact disjoint_left.mp (orth ne) (mem_image_of_mem p (spec i n h).1)
        ⟨point j m g,(spec j m g).1,eq.symm⟩
    have row : n = m := by
      by_contra ne
      exact disjoint_left.mp (rows hn hm ne) (mem_image_of_mem p (spec i n h).2)
        ⟨point j m g,(spec j m g).2,eq.symm⟩
    subst j
    subst m
    rfl
  intro i
  apply (hit i).subset
  rintro n ⟨hn,miss⟩
  refine ⟨hd hn,fun h => miss ?_⟩
  exact ⟨point i n h,(spec i n h).1,⟨i,n,hn,h,rfl⟩,(spec i n h).2⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
