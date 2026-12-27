import Formalizations.MeetingMADInner.SquareChartSource

/-! # General relative completed-block readers

The section reader accepts a small earlier part and a later actual
initial-order section of the same capacity. All countable rows are read
within this section, leaving independently assigned channels intact. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen

variable {κ : Cardinal.{0}} {Y : Set SIndex}

/-- An arbitrary earlier set plus one later initial-order section. -/
theorem sectionReader_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0})
    {ρ : Cardinal.{0}} (hb : boundingNumber ≤ ρ) (hc : ℵ₀ < ρ.ord.cof)
    (i : SIndex) (E Q A : Set SIndex)
    (hE : E ⊆ Iio i) (hEc : #E ≤ ρ) (hQ : ∀ x ∈ Q, i ≤ x)
    (ord : InitialOrder Q ρ) (hA : A ⊆ Q) (hAc : #A = ρ) :
    Nonempty (BlockReaderData (E ∪ Q) A) := by
  let B := E ∪ Q
  have hρ := aleph0_lt_boundingNumber.trans_le hb
  have hBc : #B = ρ := by
    apply le_antisymm
    · exact (mk_union_le _ _).trans ((add_le_add hEc ord.1.le).trans_eq (add_eq_self hρ.le))
    · exact ord.1.symm.le.trans (mk_le_mk_of_subset subset_union_right)
  obtain ⟨T,hT,v,hv⟩ := reader_sequences_on_set no B hBc hρ hc
  let u (t : T) (n : ℕ) := (v t n).val
  have hu (t : T) : range (u t) ⊆ B := range_subset_iff.mpr fun n => (v t n).property
  have cover (Z : Set SIndex) (hZ : Z.Countable) (hz : Z ⊆ B) :
      ∃ t, Z ⊆ range (u t) := by
    obtain ⟨t,ht⟩ := hv (Subtype.val ⁻¹' Z) (hZ.preimage Subtype.val_injective)
    refine ⟨t,fun x hx => ?_⟩
    obtain ⟨n,hn⟩ := ht (show (⟨x,hz hx⟩ : B) ∈ Subtype.val ⁻¹' Z from hx)
    exact ⟨n,congrArg Subtype.val hn⟩
  have hQcf : ℵ₀ < Order.cof Q := by
    rw [← Ordinal.cof_type,initialOrder_type ord]
    exact hc
  have anchors (t : T) : ∃ a : Q, ∀ n, u t n ≤ a.val := by
    let Z : Set Q := Subtype.val ⁻¹' range (u t)
    obtain ⟨a,ha⟩ := countable_bound_in_section hQcf Z
      ((countable_range _).preimage Subtype.val_injective)
    refine ⟨a,fun n => ?_⟩
    rcases hu t (mem_range_self n) with he | he
    · exact (hE he).le.trans (hQ a.val a.property)
    · exact (ha ⟨u t n,he⟩ (mem_range_self n)).le
  choose a ha using anchors
  have slotsmall (t : T) : #↑(A ∩ Iic (a t).val : Set SIndex) < #A := by
    have sub : A ∩ Iic (a t).val ⊆ insert (a t).val (Q ∩ Iio (a t).val) := by
      rintro x ⟨hx,l⟩
      rcases (show x ≤ (a t).val from l).eq_or_lt with eq | lt
      · exact Or.inl eq
      · exact Or.inr ⟨hA hx,lt⟩
    rw [hAc]
    exact (mk_le_mk_of_subset sub).trans_lt (mk_insert_le.trans_lt
      (add_lt_of_lt hρ.le (ord.2 _ (a t).property) (one_lt_aleph0.trans hρ)))
  exact ⟨⟨hA.trans subset_union_right,T,u,hu,cover,fun t => (a t).val,ha,
    hb.trans_eq hAc.symm,hT.trans_eq hAc.symm,slotsmall⟩⟩

noncomputable def RelativeBlockPrefix (P : Planks Y κ) (j : P.roots) : Set SIndex :=
  (Y ∩ Iio j.val) ∪ P.slab j.val

theorem relativePrefix_card (P : Planks Y κ) (ord : InitialOrder Y (Order.succ κ))
    (hk : ℵ₀ ≤ κ) (j : P.roots) : #(RelativeBlockPrefix P j) = κ := by
  have hE := Order.lt_succ_iff.mp (ord.2 j.val (P.mem _ j.property))
  have hj := (P.full j.val j.property).1
  apply le_antisymm
  · exact (mk_union_le _ _).trans ((add_le_add hE hj.le).trans_eq (add_eq_self hk))
  · exact hj.symm.le.trans (mk_le_mk_of_subset subset_union_right)

/-- A local successor frame with predecessor of uncountable cofinality. -/
theorem relativeBlockReader_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0})
    (P : Planks Y κ) (ord : InitialOrder Y (Order.succ κ))
    (hb : boundingNumber ≤ κ) (hc : ℵ₀ < κ.ord.cof) (j : P.roots)
    {A : Set SIndex} (hA : A ⊆ P.slab j.val) (hAc : #A = κ) :
    Nonempty (BlockReaderData (RelativeBlockPrefix P j) A) :=
  sectionReader_of_noInnerMeasurable no hb hc j.val (Y ∩ Iio j.val) (P.slab j.val) A
    inter_subset_right (Order.lt_succ_iff.mp (ord.2 _ (P.mem _ j.property)))
    (P.ge j.val j.property) (P.full j.val j.property) hA hAc

/-- A point in the local prefix before a root belongs to an earlier
plank, and every completed earlier plank prefix is wholly before the root. -/
theorem earlierBlock_of_point (P : Planks Y κ) (I : RootIndex P)
    (β : LocalIndex κ) (z : SIndex) (hz : z ∈ Y ∩ Iio (I.point β).val) :
    ∃ x < β, z ∈ P.slab (I.point x).val := by
  obtain ⟨a,ha,hza⟩ := P.cover z hz.1
  obtain ⟨x,hx⟩ := I.onto ⟨a,ha⟩
  have hxlt : I.point x < I.point β := by
    change (I.point x).val < (I.point β).val
    rw [hx]
    exact (P.ge a ha z hza).trans_lt hz.2
  exact ⟨x,I.mono.lt_iff_lt.mp hxlt,by rwa [hx]⟩

theorem completedPrefix_before (P : Planks Y κ) (I : RootIndex P)
    {x β : LocalIndex κ} (hx : x < β) :
    RelativeBlockPrefix P (I.point x) ⊆ Y ∩ Iio (I.point β).val := by
  intro z hz
  rcases hz with e | e
  · exact ⟨e.1,e.2.trans (show (I.point x).val < (I.point β).val from I.mono hx)⟩
  · exact ⟨P.sub _ (I.point x).property e,
      P.before _ (I.point x).property _ (I.point β).property (I.mono hx) z e⟩

theorem earlierPrefix_nested (P : Planks Y κ) (I : RootIndex P)
    {x y : LocalIndex κ} (h : x ≤ y) :
    RelativeBlockPrefix P (I.point x) ⊆ RelativeBlockPrefix P (I.point y) := by
  rcases h.eq_or_lt with eq | lt
  · exact eq ▸ subset_refl _
  · exact (completedPrefix_before P I lt).trans subset_union_left

/-- Countable sets in a limit root of uncountable cofinality reuse one
completed earlier relative prefix: no dedicated channel at this root. -/
theorem relativePrefix_reuse_at_uncountable_root (P : Planks Y κ) (I : RootIndex P)
    (β : LocalIndex κ) (hc : ℵ₀ < Order.cof (Iio β))
    (Z : Set SIndex) (hZ : Z.Countable) (hsub : Z ⊆ Y ∩ Iio (I.point β).val) :
    ∃ x < β, Z ⊆ RelativeBlockPrefix P (I.point x) := by
  let C (x : Iio β) := RelativeBlockPrefix P (I.point x.val)
  have hmono : Monotone C := fun i j h => earlierPrefix_nested P I h
  have hcov : Z ⊆ ⋃ x : Iio β, C x := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := earlierBlock_of_point P I β z (hsub hz)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Or.inr hz⟩
  obtain ⟨x,hx⟩ := nested_countable_reuse hc C hmono hZ hcov
  exact ⟨x.val,x.property,hx⟩

/-- At any nonempty predecessor index of countable cofinality, the
relative prefix is a union of countably many earlier completed prefixes.
The zero index is handled separately by the empty prefix. -/
theorem countable_root_prefix_union (P : Planks Y κ) (I : RootIndex P)
    (β : LocalIndex κ) (hβ : (Iio β).Nonempty) (hc : Order.cof (Iio β) ≤ ℵ₀) :
    ∃ x : ℕ → Iio β,
      Y ∩ Iio (I.point β).val = ⋃ n, RelativeBlockPrefix P (I.point (x n).val) := by
  obtain ⟨F,hF,hcard⟩ := Order.exists_cof_eq (Iio β)
  have hFcount := le_aleph0_iff_set_countable.mp (hcard.trans_le hc)
  have hFne : F.Nonempty := by
    obtain ⟨b,hb⟩ := hβ
    obtain ⟨x,hx,_⟩ := hF (⟨b,hb⟩ : Iio β)
    exact ⟨x,hx⟩
  obtain ⟨g,hg⟩ := hFcount.exists_eq_range hFne
  refine ⟨g,Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨x,hx,hzx⟩ := earlierBlock_of_point P I β z hz
    obtain ⟨y,hy,hxy⟩ := hF (⟨x,hx⟩ : Iio β)
    rw [hg] at hy
    obtain ⟨n,rfl⟩ := hy
    exact mem_iUnion.mpr ⟨n,earlierPrefix_nested P I hxy (Or.inr hzx)⟩
  · rintro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact completedPrefix_before P I (g n).property hn

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.sectionReader_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.relativeBlockReader_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.relativePrefix_reuse_at_uncountable_root
#print axioms Formalizations.MeetingMADInner.countable_root_prefix_union