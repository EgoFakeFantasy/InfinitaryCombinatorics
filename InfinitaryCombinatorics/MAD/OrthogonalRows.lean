import InfinitaryCombinatorics.MAD.TightObstruction
import Mathlib.Tactic.TFAE

/-!
# Orthogonal ideals and the bounding number

Guzmán-González, Hrušák, Martínez-Ranero and Ramos-García,
*Generic existence of MAD families*, Proposition 3.1,
DOI 10.1017/jsl.2016.54. We state the size range explicitly: above the
continuum there are no AD families on ℕ of the requested size. A row to
be met must be infinite. The negative direction uses finite sections
rather than the compactness of the eventually-zero complement.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

namespace TightGrid

theorem row_infinite (n : ℕ) : (row n).Infinite :=
  infinite_range_of_injective (fun _ _ e => (Nat.pair_eq_pair.mp e).2)

theorem disjoint_rows : Pairwise (fun i j => Disjoint (row i) (row j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨m,rfl⟩ ⟨n,e⟩
  exact h (Nat.pair_eq_pair.mp e).1.symm

private theorem unbounded_size {κ : Cardinal} (hb : boundingNumber ≤ κ) (hc : κ ≤ 𝔠) :
    ∃ F : Set (ℕ → ℕ), (¬ ∃ g, ∀ f ∈ F, EventuallyLE f g) ∧ #F = κ := by
  obtain ⟨F,hf,hF⟩ := (show boundingNumber ∈ unboundedCardinals from
    csInf_mem unboundedCardinals_nonempty)
  have he : #(ℕ → ℕ) = 𝔠 := by simp only [mk_arrow,mk_nat,lift_id,aleph0_power_aleph0]
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp ((mk_out κ).le.trans (hc.trans he.ge))
  have hu := (mk_range_eq u u.injective).trans (mk_out κ)
  refine ⟨F ∪ range u,fun ⟨g,h⟩ => hf ⟨g,fun f e => h f (Or.inl e)⟩,
    le_antisymm ((mk_union_le _ _).trans ?_) (hu.ge.trans (mk_le_mk_of_subset subset_union_right))⟩
  rw [hu,hF,add_comm,Cardinal.add_eq_left (aleph0_lt_boundingNumber.le.trans hb) hb]

/-- The obstruction already works for a fixed partition. In particular any
orthogonal set misses one entire row, not merely all but finitely many points. -/
theorem obstruction {κ : Cardinal} (hb : boundingNumber ≤ κ) (hc : κ ≤ 𝔠) :
    ∃ A : Set (Set ℕ), R0.AlmostDisjoint A ∧ #A = κ ∧ (∀ n, row n ∈ Orthogonal A) ∧
      ∀ s ∈ Orthogonal A, ∃ n, Disjoint (row n) s := by
  classical
  obtain ⟨F,hf,hF⟩ := unbounded_size hb hc
  obtain ⟨M,hm,he⟩ := spectrum_max.1
  obtain ⟨u⟩ := (Cardinal.le_def F M).mp (hF.le.trans (hc.trans he.ge))
  let d (f : F) := Nat.nth (u f).val.Mem
  have hi (f : F) : (u f).val.Infinite := hm.1.2.1 _ (u f).property
  have hs (f : F) : StrictMono (d f) := Nat.nth_strictMono (p := (· ∈ (u f).val)) (hi f)
  have hr (f : F) : range (d f) = (u f).val :=
    Nat.range_nth_of_infinite (p := (· ∈ (u f).val)) (hi f)
  have ha (f g : F) (e : f ≠ g) : (range (d f) ∩ range (d g)).Finite := by
    rw [hr,hr]
    exact hm.1.2.2 _ (u f).property _ (u g).property
      (fun h => e (u.injective (Subtype.ext h)))
  let b (f : F) := block (d f) f.val
  have inj : Function.Injective b := by
    intro f g e
    by_contra h
    have ht : (b f ∩ b g).Finite := blocks_ad (hs f) (ha f g h) _ _
    rw [← e,inter_self] at ht
    exact block_infinite (hs f) _ ht
  have he' : #(range b) = κ := (mk_range_eq b inj).trans hF
  refine ⟨range b,⟨infinite_coe_iff.mp (aleph0_le_mk_iff.mp
    (aleph0_lt_boundingNumber.le.trans (hb.trans he'.ge))),
    ADFamily.mono (ad d hs ha).2 subset_union_left⟩,he',?_,?_⟩
  · rintro n _ ⟨f,rfl⟩
    exact section_finite (hs f) _ n
  intro s h
  by_contra hn
  have hy (n : ℕ) : ∃ k, Nat.pair n k ∈ s := by
    by_contra hx
    apply hn
    refine ⟨n,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨k,rfl⟩ hk
    exact hx ⟨k,hk⟩
  choose y hy using hy
  apply hf
  refine ⟨Cichon.hull y,fun f h' => ?_⟩
  exact bound_of_selector (hs ⟨f,h'⟩) hy (h (b ⟨f,h'⟩) (mem_range_self _))

/-- Place the grid in any specified countable family of disjoint infinite
rows. The range is precisely their union, not merely an infinite subgrid. -/
theorem embed_rows {C : ℕ → Set ℕ} (hi : ∀ n, (C n).Infinite)
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) :
    ∃ e : ℕ ↪ ℕ, ∀ n, e '' row n = C n := by
  let v (n : ℕ) := Nat.nth (C (Nat.unpair n).1).Mem (Nat.unpair n).2
  have he (i k : ℕ) : v (Nat.pair i k) = Nat.nth (C i).Mem k := by
    simp only [v,Nat.unpair_pair]
  have hm (i k : ℕ) : Nat.nth (C i).Mem k ∈ C i :=
    Nat.nth_mem_of_infinite (p := (· ∈ C i)) (hi i) _
  have inj : Function.Injective v := by
    intro n m
    rw [← Nat.pair_unpair n,← Nat.pair_unpair m,he,he]
    intro h
    have h' : (Nat.unpair n).1 = (Nat.unpair m).1 := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) (hm _ _) (h.symm ▸ hm _ _)
    rw [h'] at h
    exact Nat.pair_eq_pair.mpr ⟨h',
      (Nat.nth_strictMono (p := (· ∈ C (Nat.unpair m).1)) (hi _)).injective h⟩
  refine ⟨⟨v,inj⟩,fun n => ?_⟩
  change v '' (range (Nat.pair n)) = C n
  have h : range (Nat.nth (C n).Mem) = C n := Nat.range_nth_of_infinite (p := (· ∈ C n)) (hi n)
  rw [← h]
  ext x
  exact ⟨by
    rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,(he n k).symm⟩,by
    rintro ⟨k,rfl⟩
    exact ⟨_,mem_range_self k,he n k⟩⟩

/-- Local negative lemma for a countable node: the AD family lives
entirely in its immediate successor rows. Any orthogonal set must miss
at least one whole row. -/
theorem local_obstruction {κ : Cardinal} (hb : boundingNumber ≤ κ) (hc : κ ≤ 𝔠)
    {C : ℕ → Set ℕ} (hi : ∀ n, (C n).Infinite)
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) :
    ∃ A : Set (Set ℕ), R0.AlmostDisjoint A ∧ #A = κ ∧
      (∀ a ∈ A, a ⊆ ⋃ n, C n) ∧ (∀ n, C n ∈ Orthogonal A) ∧
      ∀ s ∈ Orthogonal A, ∃ n, Disjoint (C n) s := by
  obtain ⟨e,he⟩ := embed_rows hi hd
  obtain ⟨A,ha,hk,ho,hn⟩ := obstruction hb hc
  refine ⟨image e '' A,R0.almostDisjoint_map e ha,
    (mk_image_eq e.injective.image_injective).trans hk,?_,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩ _ ⟨x,_,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨(Nat.unpair x).1,?_⟩
    rw [← he]
    exact mem_image_of_mem e ⟨_,Nat.pair_unpair x⟩
  · rintro n _ ⟨a,h,rfl⟩
    rw [← he,← image_inter e.injective]
    exact (ho n a h).image _
  · intro s h
    have hs : e ⁻¹' s ∈ Orthogonal A := by
      intro a ha'
      apply ((h _ (mem_image_of_mem (image e) ha')).preimage e.injective.injOn).subset
      exact fun x hx => ⟨hx.1,mem_image_of_mem _ hx.2⟩
    obtain ⟨n,hn'⟩ := hn _ hs
    refine ⟨n,?_⟩
    rw [← he]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h'
    exact Set.disjoint_left.mp hn' hx h'

end TightGrid

/-- Proposition 3.1. In the diagonal (second) clause the rows need not
even be infinite. The last four clauses are tests on infinite rows. -/
theorem orthogonal_rows_tfae {κ : Cardinal} (hc : κ ≤ 𝔠) :
    List.TFAE [
      κ < boundingNumber,
      ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A = κ →
        ∀ C : ℕ → Set ℕ, (∀ n, C n ∈ Orthogonal A) →
          ∃ s ∈ Orthogonal A, ∀ n, AlmostSubset (C n) s,
      ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A = κ →
        ∀ C : ℕ → Set ℕ, (∀ n, C n ∈ Orthogonal A) → (∀ n, (C n).Infinite) →
          ∃ s ∈ Orthogonal A, ∀ n, (C n ∩ s).Infinite,
      ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A = κ →
        ∀ C : ℕ → Set ℕ, (∀ n, C n ∈ Orthogonal A) → (∀ n, (C n).Infinite) →
          ∃ s ∈ Orthogonal A, ∀ n, (C n ∩ s).Nonempty,
      ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A = κ →
        ∀ C : ℕ → Set ℕ, (∀ n, C n ∈ Orthogonal A) → (∀ n, (C n).Infinite) →
          Pairwise (fun i j => Disjoint (C i) (C j)) →
          ∃ s ∈ Orthogonal A, ∀ n, (C n ∩ s).Infinite,
      ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A = κ →
        ∀ C : ℕ → Set ℕ, (∀ n, C n ∈ Orthogonal A) → (∀ n, (C n).Infinite) →
          Pairwise (fun i j => Disjoint (C i) (C j)) →
          ∃ s ∈ Orthogonal A, ∀ n, (C n ∩ s).Nonempty] := by
  tfae_have 1 → 2 := by
    intro h A _ e C ho
    obtain ⟨s,_,hs,hc'⟩ := diagonal_orthogonal (e.trans_lt h) C ho
    exact ⟨s,hs,hc'⟩
  tfae_have 2 → 3 := by
    intro h A ha e C ho hi
    obtain ⟨s,hs,hh⟩ := h A ha e C ho
    refine ⟨s,hs,fun n hf => hi n ?_⟩
    apply ((hh n).union hf).subset
    intro x hx
    by_cases h' : x ∈ s
    · exact Or.inr ⟨hx,h'⟩
    · exact Or.inl ⟨hx,h'⟩
  tfae_have 3 → 4 := by
    intro h A ha e C ho hi
    obtain ⟨s,hs,hh⟩ := h A ha e C ho hi
    exact ⟨s,hs,fun n => (hh n).nonempty⟩
  tfae_have 3 → 5 := fun h A ha e C ho hi _ => h A ha e C ho hi
  tfae_have 4 → 6 := fun h A ha e C ho hi _ => h A ha e C ho hi
  tfae_have 5 → 6 := by
    intro h A ha e C ho hi hd
    obtain ⟨s,hs,hh⟩ := h A ha e C ho hi hd
    exact ⟨s,hs,fun n => (hh n).nonempty⟩
  tfae_have 6 → 1 := by
    intro h
    by_contra! h'
    obtain ⟨A,ha,e,ho,hn⟩ := TightGrid.obstruction h' hc
    obtain ⟨s,hs,hh⟩ := h A ha e TightGrid.row ho TightGrid.row_infinite TightGrid.disjoint_rows
    obtain ⟨n,hd⟩ := hn s hs
    obtain ⟨x,hx⟩ := hh n
    exact Set.disjoint_left.mp hd hx.1 hx.2
  tfae_finish

end InfinitaryCombinatorics.MADTheory
