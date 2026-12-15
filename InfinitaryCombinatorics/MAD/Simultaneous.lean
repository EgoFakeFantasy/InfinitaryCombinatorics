import InfinitaryCombinatorics.MAD.WeakSeparation

/-! Simultaneous extension below ap, including uncountable lists.
First refine on disjoint intervals controlled by b. Only the < b case of
the general indexed refinement theorem is needed here; weak separation
then pays all positive requests with a single orthogonal set. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Invariants.Cichon

variable {ι : Type} {A : Set (Set ℕ)}

/-- Indexed, not just setwise: repeats in the input are allowed, but even
in that case different indices receive almost disjoint infinite pieces. -/
theorem ad_refine_lt_b (hi : #ι < boundingNumber) (X : ι → Set ℕ)
    (hx : ∀ i, (X i).Infinite) :
    ∃ Y : ι → Set ℕ, (∀ i, Y i ⊆ X i ∧ (Y i).Infinite) ∧
      ∀ i j, i ≠ j → (Y i ∩ Y j).Finite := by
  classical
  obtain ⟨S,hm,_⟩ := spectrum_max.1
  obtain ⟨e⟩ : Nonempty (ι ↪ S) :=
    hi.le.trans (boundingNumber_le_mad_card hm)
  choose u hu hu' using fun i n => infinite_tail_point (hx i) n
  obtain ⟨g,hg⟩ := bound_family hi u
  let t := stop g 0
  have ht : StrictMono t := stop_lt g 0
  let Y (i) := X i ∩ blocks g (e i).val
  refine ⟨Y,fun i => ⟨inter_subset_left,?_⟩,fun i j ne => ?_⟩
  · obtain ⟨N,hN⟩ := hg i
    intro hf
    obtain ⟨K,hK⟩ := hf.bddAbove
    obtain ⟨k,hk,hk'⟩ := (hm.1.2.1 _ (e i).property).exists_gt (max K N)
    have lo := hu' i (t k)
    have up : u i (t k) < t (k+1) := Nat.lt_succ_of_le
      ((hN _ (((le_max_right K N).trans hk'.le).trans (ht.id_le k))).trans
        (le_hull _ le_rfl))
    have he : u i (t k) ∈ Y i := ⟨hu _ _,k,hk,lo,up⟩
    exact (((le_max_left K N).trans_lt hk').trans_le ((ht.id_le k).trans lo)).not_ge (hK he)
  · have hf := hm.1.2.2 _ (e i).property _ (e j).property
      (fun he => ne (e.injective (Subtype.ext he)))
    apply (hf.biUnion (t := fun k => {m | m < t (k+1)})
      (fun k _ => finite_lt_nat _)).subset
    rintro n ⟨⟨_,k,hk,hl,hr⟩,⟨_,l,hl',hlo,hhi⟩⟩
    have lt : k < l+1 := ht.lt_iff_lt.mp (hl.trans_lt hhi)
    have gt : l < k+1 := ht.lt_iff_lt.mp (hlo.trans_lt hr)
    have he : k = l := by omega
    exact mem_iUnion₂.mpr ⟨k,⟨hk,he.symm ▸ hl'⟩,hr⟩

/-- One new orthogonal set meets all given positive sets infinitely often.
This cuts down to their union and allows an empty list. -/
theorem simultaneous_escape_lt_ap (ha : ADFamily A) (hc : #A < almostDisjointSeparationNumber)
    (hi : #ι < almostDisjointSeparationNumber) (X : ι → Set ℕ)
    (hx : ∀ i, ¬ InIdeal A (X i)) :
    ∃ b ⊆ ⋃ i, X i, b ∈ Orthogonal A ∧ ∀ i, (X i ∩ b).Infinite := by
  classical
  have sm := (hc.trans_le separation_bounds.2).trans_le boundingNumber_le_almostDisjointnessNumber
  choose S hs ht ho using fun i => small_escape ha (hx i) sm
  obtain ⟨Y,hy,hpair⟩ := ad_refine_lt_b (hi.trans_le separation_bounds.2) S ht
  have cross (i) (a) (h : a ∈ A) : (Y i ∩ a).Finite :=
    (ho i a h).subset (inter_subset_inter (hy i).1 Subset.rfl)
  have dis (i) : Y i ∉ A :=
    fun h => (hy i).2 (by simpa using cross i _ h)
  have ad : ADFamily (A ∪ range Y) := by
    constructor
    · rintro a (h | ⟨i,rfl⟩)
      · exact ha.1 _ h
      · exact (hy i).2
    · rintro a (h | ⟨i,rfl⟩) b (h' | ⟨j,rfl⟩) hn
      · exact ha.2 a h b h' hn
      · rw [inter_comm]; exact cross j a h
      · exact cross i b h'
      · exact hpair i j (fun he => hn (congrArg _ he))
  have un : ℵ₀ ≤ almostDisjointSeparationNumber :=
    aleph0_lt_aleph_one.le.trans (pseudo_bounds.1.trans separation_bounds.1)
  have size := (mk_union_le A (range Y)).trans_lt
    (add_lt_of_lt un hc (mk_range_le.trans_lt hi))
  obtain ⟨D,hD⟩ := weaklySeparable_of_card_lt ad size (range Y) subset_union_right
  refine ⟨D ∩ ⋃ i, X i,inter_subset_right,fun a h => ?_,fun i => ?_⟩
  · apply not_infinite.mp
    intro hin
    obtain ⟨i,he⟩ := (hD a (Or.inl h)).1
      (by apply hin.mono; exact fun _ h' => ⟨h'.2,h'.1.1⟩)
    exact dis i (he.symm ▸ h)
  · have hit := (hD (Y i) (Or.inr (mem_range_self i))).2 (mem_range_self i)
    apply hit.mono
    intro n hn
    have h := hs i ((hy i).1 hn.1)
    exact ⟨h,hn.2,mem_iUnion.mpr ⟨i,h⟩⟩

/-- Positive requests need no positivity oracle: test each at its own stage.
The infinite seed ensures that the universal request is always positive. -/
theorem extend_lt_ap (ha : R0.AlmostDisjoint A) (hc : #A < almostDisjointSeparationNumber)
    (hi : #ι < almostDisjointSeparationNumber) (X : ι → Set ℕ) :
    ∃ b : Set ℕ, b.Infinite ∧ b ∈ Orthogonal A ∧
      ∀ i, ¬ InIdeal A (X i) → (X i ∩ b).Infinite := by
  classical
  let S := insert (univ : Set ℕ) (range X)
  let D := {s ∈ S | ¬ InIdeal A s}
  have h : 1 < almostDisjointSeparationNumber :=
    one_lt_aleph0.trans_le (aleph0_lt_aleph_one.le.trans
      (pseudo_bounds.1.trans separation_bounds.1))
  have size : #D < almostDisjointSeparationNumber := by
    apply (mk_le_mk_of_subset (sep_subset _ _)).trans_lt
    have eq : S = {Set.univ} ∪ range X := by simp [S]
    rw [eq]
    apply (mk_union_le _ _).trans_lt
    rw [mk_singleton]
    exact add_lt_of_lt (aleph0_lt_aleph_one.le.trans
      (pseudo_bounds.1.trans separation_bounds.1)) h (mk_range_le.trans_lt hi)
  obtain ⟨b,_,ho,hb⟩ := simultaneous_escape_lt_ap ha.2 hc size
    (fun s : D => s.val) (fun s => s.property.2)
  refine ⟨b,?_,ho,fun i hp => hb ⟨_,Or.inr (mem_range_self i),hp⟩⟩
  exact (hb ⟨univ,mem_insert _ _,ideal_proper_of_infinite_ad ha⟩).mono inter_subset_right

end InfinitaryCombinatorics.MADTheory
