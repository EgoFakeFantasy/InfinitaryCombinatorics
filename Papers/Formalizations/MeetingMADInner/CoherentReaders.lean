import Formalizations.MeetingMADInner.BlockReaders

/-! # Chronological coherent reader recursion

The chart system is indexed by actual roots, with smaller-root initial
segments as predecessors. Each chart includes all the actual predecessor
channels it reads. The derived limit section reuses previously scheduled
outputs; its own fresh disjoint channel is neither assumed nor needed.

The abstract chart source is separate from the weak-square construction
that supplies it. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen

structure ChartSystem (J : Type) where
  root : J → SIndex
  cap : J → Cardinal
  large : ∀ j, boundingNumber ≤ cap j
  cof : ∀ j, ℵ₀ < (cap j).ord.cof
  slots : J → Set SIndex
  slotsOrder : ∀ j, InitialOrder (slots j) (cap j)
  later : ∀ j x, x ∈ slots j → root j ≤ x
  distinct : ∀ j k, j ≠ k → Disjoint (slots j) (slots k)
  seed : J → Set SIndex
  seedCard : ∀ j, #(seed j) ≤ cap j
  seedBelow : ∀ j, seed j ⊆ Iio (root j)
  pred : J → Set J
  predCard : ∀ j, #(pred j) ≤ cap j
  earlier : ∀ j k, k ∈ pred j → root k < root j
  predCap : ∀ j k, k ∈ pred j → cap k ≤ cap j
  predSlots : ∀ j k, k ∈ pred j → slots k ⊆ Iio (root j)

variable {J : Type} (R : ChartSystem J)

private theorem chartWF : WellFounded (fun k j : J => R.root k < R.root j) :=
  InvImage.wf R.root wellFounded_lt

noncomputable def chartCoords : J → Set SIndex :=
  (chartWF R).fix (C := fun _ => Set SIndex) fun j prev =>
    R.slots j ∪ R.seed j ∪ ⋃ k : R.pred j, prev k.val (R.earlier j k.val k.property)

theorem chartCoords_eq (j : J) : chartCoords R j =
    R.slots j ∪ R.seed j ∪ ⋃ k : R.pred j, chartCoords R k.val := by
  unfold chartCoords
  rw [WellFounded.fix_eq]

theorem chartSlots_subset (j : J) : R.slots j ⊆ chartCoords R j := by
  rw [chartCoords_eq]
  exact subset_union_left.trans subset_union_left

theorem chartSeed_subset (j : J) : R.seed j ⊆ chartCoords R j := by
  rw [chartCoords_eq]
  exact subset_union_right.trans subset_union_left

theorem chartPred_subset {j k : J} (hk : k ∈ R.pred j) :
    chartCoords R k ⊆ chartCoords R j := by
  rw [chartCoords_eq R j]
  exact (subset_iUnion (fun k : R.pred j => chartCoords R k.val) ⟨k,hk⟩).trans subset_union_right

theorem chartCoords_bound (j : J) : chartCoords R j ⊆ Iio (R.root j) ∪ R.slots j := by
  induction j using (chartWF R).induction with
  | h j ih =>
    rw [chartCoords_eq]
    rintro x ((hs | hs) | hprev)
    · exact Or.inr hs
    · exact Or.inl (R.seedBelow j hs)
    obtain ⟨k,hk⟩ := mem_iUnion.mp hprev
    rcases ih k.val (R.earlier j k.val k.property) hk with e | e
    · exact Or.inl (e.trans (R.earlier j k.val k.property))
    · exact Or.inl (R.predSlots j k.val k.property e)

theorem chartCoords_card (j : J) : #(chartCoords R j) = R.cap j := by
  apply le_antisymm
  · induction j using (chartWF R).induction with
    | h j ih =>
      have hi : ℵ₀ ≤ R.cap j := aleph0_lt_boundingNumber.le.trans (R.large j)
      have hp : #(⋃ k : R.pred j, chartCoords R k.val) ≤ R.cap j :=
        union_size hi (R.predCard j) (fun k =>
          (ih k.val (R.earlier j k.val k.property)).trans (R.predCap j k.val k.property))
      rw [chartCoords_eq]
      have hbase := (mk_union_le (R.slots j) (R.seed j)).trans
        ((add_le_add (R.slotsOrder j).1.le (R.seedCard j)).trans_eq (add_eq_self hi))
      exact (mk_union_le _ _).trans ((add_le_add hbase hp).trans_eq (add_eq_self hi))
  · exact (R.slotsOrder j).1.symm.le.trans (mk_le_mk_of_subset (chartSlots_subset R j))

/-- Every chart has its actual reader data using its own previously
reserved channel. The recursion never schedules a reader after its own
output channel or uses a nonlocal support. -/
theorem chartReader_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0}) (j : J) :
    Nonempty (BlockReaderData (chartCoords R j) (R.slots j)) := by
  let B := chartCoords R j
  have hκ : ℵ₀ < R.cap j := aleph0_lt_boundingNumber.trans_le (R.large j)
  obtain ⟨T,hT,v,hv⟩ := reader_sequences_on_set no B (chartCoords_card R j) hκ (R.cof j)
  let u (t : T) (n : ℕ) := (v t n).val
  have hu (t : T) : range (u t) ⊆ B := range_subset_iff.mpr fun n => (v t n).property
  have cover (Y : Set SIndex) (hY : Y.Countable) (hYB : Y ⊆ B) :
      ∃ t, Y ⊆ range (u t) := by
    obtain ⟨t,ht⟩ := hv (Subtype.val ⁻¹' Y) (hY.preimage Subtype.val_injective)
    refine ⟨t,fun x hx => ?_⟩
    obtain ⟨n,hn⟩ := ht (show (⟨x,hYB hx⟩ : B) ∈ Subtype.val ⁻¹' Y from hx)
    exact ⟨n,congrArg Subtype.val hn⟩
  have hs : ℵ₀ < Order.cof (R.slots j) := by
    rw [← Ordinal.cof_type,initialOrder_type (R.slotsOrder j)]
    exact R.cof j
  have anchors (t : T) : ∃ a : R.slots j, ∀ n, u t n ≤ a.val := by
    let Y : Set (R.slots j) := Subtype.val ⁻¹' range (u t)
    obtain ⟨a,ha⟩ := countable_bound_in_section hs Y
      ((countable_range _).preimage Subtype.val_injective)
    refine ⟨a,fun n => ?_⟩
    rcases chartCoords_bound R j (hu t (mem_range_self n)) with e | e
    · exact e.le.trans (R.later j a.val a.property)
    · exact (ha ⟨u t n,e⟩ (mem_range_self n)).le
  choose a ha using anchors
  have small (t : T) : #↑(R.slots j ∩ Iic (a t).val : Set SIndex) < #(R.slots j) := by
    have sub : R.slots j ∩ Iic (a t).val ⊆ insert (a t).val (R.slots j ∩ Iio (a t).val) := by
      rintro x ⟨hx,l⟩
      rcases (show x ≤ (a t).val from l).eq_or_lt with eq | lt
      · exact Or.inl eq
      · exact Or.inr ⟨hx,lt⟩
    rw [(R.slotsOrder j).1]
    exact (mk_le_mk_of_subset sub).trans_lt (mk_insert_le.trans_lt
      (add_lt_of_lt hκ.le ((R.slotsOrder j).2 _ (a t).property) (one_lt_aleph0.trans hκ)))
  exact ⟨⟨chartSlots_subset R j,T,u,hu,cover,fun t => (a t).val,ha,
    (R.large j).trans_eq (R.slotsOrder j).1.symm,
    hT.trans_eq (R.slotsOrder j).1.symm,small⟩⟩

/-- General (noninitial) coherent limit reuse: countably many points in
an increasing family of earlier chart sections lie in one actual chart,
provided its ordering has uncountable cofinality. -/
theorem nested_countable_reuse {K : Type} [LinearOrder K]
    (hcf : ℵ₀ < Order.cof K) (C : K → Set SIndex) (hmono : Monotone C)
    {Y : Set SIndex} (hY : Y.Countable) (hsub : Y ⊆ ⋃ k, C k) :
    ∃ k, Y ⊆ C k := by
  choose f hf using fun y : Y => mem_iUnion.mp (hsub y.property)
  let : Countable Y := hY.to_subtype
  have hcount := countable_range f
  have hn : ¬ IsCofinal (range f) := fun hc =>
    hcf.not_ge ((Order.cof_le hc).trans (le_aleph0_iff_set_countable.mpr hcount))
  obtain ⟨k,hk⟩ := not_isCofinal_iff.mp hn
  exact ⟨k,fun x hx => hmono (hk _ (mem_range_self (⟨x,hx⟩ : Y))).le (hf ⟨x,hx⟩)⟩

theorem coherent_chart_reuse {K : Type} [LinearOrder K]
    (hcf : ℵ₀ < Order.cof K) (js : K → J)
    (hpred : ∀ i j, i < j → js i ∈ R.pred (js j))
    {Y : Set SIndex} (hY : Y.Countable)
    (hsub : Y ⊆ ⋃ k, chartCoords R (js k)) :
    ∃ k, Y ⊆ chartCoords R (js k) :=
  nested_countable_reuse hcf (fun k => chartCoords R (js k))
    (fun i j h => h.eq_or_lt.elim (fun eq => eq ▸ le_rfl) (fun lt => chartPred_subset R (hpred i j lt)))
    hY hsub

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.chartCoords_bound
#print axioms Formalizations.MeetingMADInner.chartCoords_card
#print axioms Formalizations.MeetingMADInner.chartReader_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.nested_countable_reuse
#print axioms Formalizations.MeetingMADInner.coherent_chart_reuse