import Mathlib.Topology.Separation.Regular
import InfinitaryCombinatorics.MAD.Psi
import InfinitaryCombinatorics.MAD.PositiveDiagonal

/-!
# Normal Isbell–Mrówka spaces and partitioners

Hrušák, *Almost disjoint families and topology*, §3.2, Proposition 5
and the Jones bound. The separation tested here is two-sided modulo
finite sets, not the weaker infinite-meeting condition.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal MADTheory Invariants
variable {A : Set (Set ℕ)} {B : Set A} {D : Set ℕ}

/-- A partitioner of A selecting exactly the members of B. -/
def Partitions (B : Set A) (D : Set ℕ) : Prop :=
  (∀ a ∈ B, (a.val \ D).Finite) ∧ ∀ a ∉ B, (a.val ∩ D).Finite

/-- The only possible clopen lift of a partitioner on the natural points. -/
def region (B : Set A) (D : Set ℕ) : Set (PsiSpace A) :=
  {x | match x with
    | nat n => n ∈ D
    | point a => a ∈ B}

theorem region_clopen_iff : IsClopen (region B D) ↔ Partitions B D := by
  constructor
  · intro hc
    refine ⟨fun a h => hc.2 a h,fun a h => ?_⟩
    have hf := hc.1.isOpen_compl a h
    exact hf.subset (fun _ hx => ⟨hx.1,fun hn => hn hx.2⟩)
  · rintro ⟨h,k⟩
    refine ⟨isOpen_compl_iff.mp ?_,fun a ha => h a ha⟩
    intro a ha
    exact (k a ha).subset (fun _ hx => ⟨hx.1,not_not.mp hx.2⟩)

theorem Partitions.traces (ha : ADFamily A) (h : Partitions B D) :
    MADTheory.traces A D = Subtype.val '' B := by
  ext a
  constructor
  · rintro ⟨hm,hi⟩
    refine ⟨⟨a,hm⟩,?_,rfl⟩
    by_contra hn
    exact hi ((h.2 _ hn).subset fun _ hx => ⟨hx.2,hx.1⟩)
  · rintro ⟨a,hm,rfl⟩
    refine ⟨a.property,?_⟩
    apply ((ha.1 _ a.property).sdiff (h.1 a hm)).mono
    exact fun _ hx => ⟨Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩,hx.1⟩

/-- 只需把第一个闭集中的非孤立点分出来。再在孤立点上补入 S、删去 T，
即可得到分离这两个闭集的开闭集。 -/
theorem clopen_between_partitioned {S T : Set (PsiSpace A)}
    (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T)
    {D : Set ℕ} (hD : Partitions (point ⁻¹' S) D) :
    ∃ U, IsClopen U ∧ S ⊆ U ∧ T ⊆ Uᶜ := by
  let E := (D ∪ nat ⁻¹' S) \ (nat ⁻¹' T)
  refine ⟨region (point ⁻¹' S) E,region_clopen_iff.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    have hf := ht.isOpen_compl a (Set.disjoint_left.mp hd ha)
    apply ((hD.1 a ha).union hf).subset
    rintro n ⟨hn,he⟩
    by_cases m : n ∈ D
    · exact Or.inr ⟨hn,fun hn' => he ⟨Or.inl m,hn'⟩⟩
    · exact Or.inl ⟨hn,m⟩
  · intro a ha
    have hf := hs.isOpen_compl a ha
    apply ((hD.2 a ha).union hf).subset
    rintro n ⟨hn,(m|m),_⟩
    · exact Or.inl ⟨hn,m⟩
    · exact Or.inr ⟨hn,fun hn' => hn' m⟩
  · rintro (n|a) h
    · exact ⟨Or.inr h,Set.disjoint_left.mp hd h⟩
    · exact h
  · rintro (n|a) h he
    · exact he.2 h
    · exact Set.disjoint_left.mp hd he h

theorem clopen_between (h : ∀ B : Set A, ∃ D, Partitions B D)
    {S T : Set (PsiSpace A)} (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T) :
    ∃ U, IsClopen U ∧ S ⊆ U ∧ T ⊆ Uᶜ := by
  obtain ⟨D, hD⟩ := h (point ⁻¹' S)
  exact clopen_between_partitioned hs ht hd hD

theorem normal_iff_partitioners :
    NormalSpace (PsiSpace A) ↔ ∀ B : Set A, ∃ D, Partitions B D := by
  constructor
  · intro h B
    have hd : Disjoint (point '' B) (point '' Bᶜ) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
      exact hb (point.inj e ▸ ha)
    obtain ⟨U,V,hu,hv,hs,ht,hdis⟩ :=
      h.normal _ _ (isClosed_image_point B) (isClosed_image_point Bᶜ) hd
    refine ⟨nat ⁻¹' U,fun a ha => hu a (hs (mem_image_of_mem _ ha)),fun a ha => ?_⟩
    exact (hv a (ht (mem_image_of_mem _ ha))).subset
      (fun _ hx => ⟨hx.1,Set.disjoint_left.mp hdis hx.2⟩)
  · intro h
    constructor
    intro S T hs ht hd
    obtain ⟨U,hU,hS,hT⟩ := clopen_between h hs ht hd
    exact ⟨U,Uᶜ,hU.2,hU.1.isOpen_compl,hS,hT,disjoint_compl_right⟩

/-- A Jones bound with no cardinal hypothesis. -/
theorem normal_power_bound (ha : ADFamily A) (h : NormalSpace (PsiSpace A)) :
    (2 : Cardinal) ^ #A ≤ 𝔠 := by
  choose f hf using normal_iff_partitioners.mp h
  have hi : Function.Injective f := by
    intro B C e
    apply Subtype.val_injective.image_injective
    rw [← (hf B).traces ha,← (hf C).traces ha,e]
  simpa only [mk_set,mk_nat,two_power_aleph0] using mk_le_of_injective hi

theorem normal_power (ha : R0.AlmostDisjoint A) (h : NormalSpace (PsiSpace A)) :
    (2 : Cardinal) ^ #A = 𝔠 := by
  refine le_antisymm (normal_power_bound ha.2 h) ?_
  rw [← two_power_aleph0]
  exact power_le_power_left two_ne_zero (aleph0_le_mk_iff.mpr ha.1.to_subtype)

/-- If an infinite subfamily has been selected, the corresponding
partitioner remains positive on every set meeting each selected row. -/
theorem Partitions.local_positive (ha : ADFamily A) (h : Partitions B D)
    (hb : B.Infinite) {s : Set ℕ} (hit : ∀ a ∈ B, (s ∩ a.val).Infinite) :
    ¬ InIdeal A (s ∩ D) := by
  intro small
  apply hb
  refine ((ideal_traces_finite ha small).preimage Subtype.val_injective.injOn).subset ?_
  intro a hm
  refine ⟨a.property,((hit a hm).sdiff (h.1 _ hm)).mono ?_⟩
  intro n hn
  exact ⟨⟨hn.1.1,Classical.byContradiction fun h => hn.2 ⟨hn.1.2,h⟩⟩,hn.1.2⟩

/-- An infinite countable collection of traces can be isolated, so no
positive restriction is maximal. -/
theorem normal_nowhereMAD (ha : ADFamily A) (h : NormalSpace (PsiSpace A)) :
    NowhereMAD A := by
  refine ⟨ha,fun s hs => ?_⟩
  have step {t : Set ℕ} (ht : t ⊆ s) (pos : ¬ InIdeal A t)
      (hc : (traces A t).Countable) : ∃ b ⊆ s, b.Infinite ∧ b ∈ Orthogonal A := by
    obtain ⟨b,hb,hi,ho⟩ := escape_of_small_traces ha pos
      ((le_aleph0_iff_set_countable.mpr hc).trans_lt
        (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber))
    exact ⟨b,hb.trans ht,hi,ho⟩
  by_cases hi : (traces A s).Infinite
  · let e := hi.natEmbedding (traces A s)
    let f (n : ℕ) : A := ⟨(e n).val,(e n).property.1⟩
    have hj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext (congrArg (Subtype.val : A → Set ℕ) he))
    obtain ⟨D,hd⟩ := normal_iff_partitioners.mp h (range f)
    have pos : ¬ InIdeal A (s ∩ D) := hd.local_positive ha (infinite_range_of_injective hj)
      (by rintro _ ⟨n,rfl⟩; exact (e n).property.2)
    refine step inter_subset_left pos (((countable_range f).image Subtype.val).mono ?_)
    rw [← hd.traces ha]
    exact fun _ hm => ⟨hm.1,hm.2.mono (inter_subset_inter_left _ inter_subset_right)⟩
  · exact step Subset.rfl hs (not_infinite.mp hi).countable

theorem not_normal_of_mad (hm : MAD A) : ¬ NormalSpace (PsiSpace A) :=
  fun h => nowhereMAD_not_MAD hm.1 (normal_nowhereMAD hm.1.2 h) hm

end InfinitaryCombinatorics.TBE.PsiSpace
