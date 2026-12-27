import Formalizations.MeetingMADInner.ReaderInput
import InfinitaryCombinatorics.MAD.AlephPlanks

/-! # Successor-height block reader inputs

The reserved output channels live inside actual planks. A derived reader
chunk at a limit of earlier planks reuses the already installed readers;
no separate disjoint channel is demanded at stationary many target cuts. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen

/-- A set whose proper initial sections are smaller than its cardinal
has exactly the initial ordinal as order type. -/
theorem initialOrder_type {A : Set SIndex} {κ : Cardinal}
    (h : InitialOrder A κ) : typeLT A = κ.ord := by
  apply le_antisymm
  · by_contra! bad
    obtain ⟨x,hx⟩ := Ordinal.typein_surj ((· < ·) : A → A → Prop) bad
    have w : #(Iio x) = κ := (congrArg Ordinal.card hx).trans (card_ord _)
    have z : #(Iio x) ≤ #↑(A ∩ Iio x.val : Set SIndex) :=
      mk_le_of_injective (f := fun y : Iio x =>
        (⟨y.val.val,y.val.property,y.property⟩ : ↑(A ∩ Iio x.val : Set SIndex)))
        (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : ↑(A ∩ Iio x.val : Set SIndex) => t.val) e)))
    exact (h.2 _ x.property).not_ge (w.symm.le.trans z)
  · exact (ord_le_type (α := A) LT.lt).trans' (h.1 ▸ le_rfl)

/-- Every countable subset of a section with uncountable cofinality is
bounded by an actual member of the section. -/
theorem countable_bound_in_section {X : Type} [LinearOrder X]
    {A : Set X} (hc : ℵ₀ < Order.cof A) (Y : Set A) (hY : Y.Countable) :
    ∃ a : A, ∀ y ∈ Y, y < a := by
  have hco : ¬ IsCofinal Y := fun hy =>
    hc.not_ge ((Order.cof_le hy).trans (le_aleph0_iff_set_countable.mpr hY))
  exact not_isCofinal_iff.mp hco

/-- If a family of downward closed sections covers the prefix at an
uncountable-cofinality cut, then every countable test is contained in one
of those SAME sections. This is the precise reuse step. -/
theorem countable_reuse_at_limit {X : Type} [LinearOrder X]
    {γ : X} {K : Type} (C : K → Set X)
    (hc : ℵ₀ < Order.cof (Iio γ))
    (_inside : ∀ k, C k ⊆ Iio γ)
    (down : ∀ k x y, y ∈ C k → x ≤ y → x ∈ C k)
    (covers : ∀ x < γ, ∃ k, x ∈ C k)
    {Y : Set X} (hY : Y.Countable) (hYγ : Y ⊆ Iio γ) :
    ∃ k, Y ⊆ C k := by
  let Z : Set (Iio γ) := Subtype.val ⁻¹' Y
  have hZ : Z.Countable := hY.preimage Subtype.val_injective
  obtain ⟨a,ha⟩ := countable_bound_in_section hc Z hZ
  obtain ⟨k,hk⟩ := covers a.val a.property
  exact ⟨k,fun x hx => down k x a.val hk (ha ⟨x,hYγ hx⟩ hx).le⟩

/-- The whole completed prefix through block j. -/
noncomputable def BlockPrefix {κ : Cardinal} (P : Planks (univ : Set SIndex) κ)
    (j : P.roots) : Set SIndex := Iio j.val ∪ P.slab j.val

theorem blockPrefix_down {κ : Cardinal} (P : Planks (univ : Set SIndex) κ)
    (j : P.roots) {x y : SIndex} (hy : y ∈ BlockPrefix P j) (hxy : x ≤ y) :
    x ∈ BlockPrefix P j := by
  rcases hy with hy | hy
  · exact Or.inl (hxy.trans_lt hy)
  obtain ⟨i,hi,hxi⟩ := P.cover x (mem_univ x)
  rcases lt_trichotomy i j.val with ilt | ieq | igt
  · exact Or.inl (P.before i hi j.val j.property ilt x hxi)
  · exact Or.inr (ieq ▸ hxi)
  · exact False.elim ((P.before j.val j.property i hi igt y hy).not_ge
      (hxy.trans' (P.ge i hi x hxi)))

theorem blockPrefix_card {κ : Cardinal} (P : Planks (univ : Set SIndex) κ)
    (hs : R0.splittingNumber = Order.succ κ) (hk : ℵ₀ ≤ κ) (j : P.roots) :
    #(BlockPrefix P j) = κ := by
  have hi : #(Iio j.val) ≤ κ := Order.lt_succ_iff.mp
    (((mk_Iio_lt j.val (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq
      (mk_ord_toType _)).trans_eq hs)
  have hj := (P.full j.val j.property).1
  apply le_antisymm
  · exact (mk_union_le _ _).trans ((add_le_add hi hj.le).trans_eq (add_eq_self hk))
  · exact hj.symm.le.trans (mk_le_mk_of_subset subset_union_right)

/-- Later channels are unnecessary at a limit block root: the prefixes
of earlier, completed blocks already contain every countable read set. -/
theorem blockPrefix_reuse_at_root {κ : Cardinal} (P : Planks (univ : Set SIndex) κ)
    (j : P.roots) (hc : ℵ₀ < Order.cof (Iio j.val))
    {Y : Set SIndex} (hY : Y.Countable) (hsub : Y ⊆ Iio j.val) :
    ∃ i : P.roots, i.val < j.val ∧ Y ⊆ BlockPrefix P i := by
  let C : {i : P.roots // i.val < j.val} → Set SIndex :=
    fun i => BlockPrefix P i.val
  have ins (i : {i : P.roots // i.val < j.val}) : C i ⊆ Iio j.val := by
    rintro x (h | h)
    · exact h.trans i.property
    · exact P.before i.val.val i.val.property j.val j.property i.property x h
  have cov (x : SIndex) (hx : x < j.val) :
      ∃ i : {i : P.roots // i.val < j.val}, x ∈ C i := by
    obtain ⟨i,hi,hxI⟩ := P.cover x (mem_univ x)
    exact ⟨⟨⟨i,hi⟩,(P.ge i hi x hxI).trans_lt hx⟩,Or.inr hxI⟩
  obtain ⟨i,hi⟩ := countable_reuse_at_limit C hc ins
    (fun i _ _ h le => blockPrefix_down P i.val h le) cov hY hsub
  exact ⟨i.val,i.property,hi⟩

/-- A native size-κ family of sequences on a set of cardinal κ with
uncountable cofinality under Dodd–Jensen's formula. -/
theorem reader_sequences_on_set (no : ¬ HasInnerMeasurable.{0})
    (B : Set SIndex) {κ : Cardinal} (hcard : #B = κ)
    (hκ : ℵ₀ < κ) (hcf : ℵ₀ < κ.ord.cof) :
    ∃ T : Type, #T ≤ κ ∧ ∃ u : T → ℕ → B,
      ∀ Y : Set B, Y.Countable → ∃ t, Y ⊆ range (u t) := by
  have e := (DoddJensen.ssh no).ssh_inclusion_cof (Y := B) (le_rfl : ℵ₀ ≤ ℵ₀)
    (hκ.trans_eq hcard.symm)
  rw [hcard, ite_eq_right hcf.not_ge] at e
  obtain ⟨F,hF,hsize⟩ := Order.exists_cof_eq (FixedSets B ℵ₀)
  have hFcard : #F ≤ κ := by rw [hsize,e]
  have henum (t : F) : ∃ f : ℕ → B, t.val.val = range f := by
    have hc := le_aleph0_iff_set_countable.mp t.val.property.le
    have hi := infinite_coe_iff.mp (aleph0_le_mk_iff.mp t.val.property.ge)
    exact hc.exists_eq_range hi.nonempty
  choose u hu using henum
  refine ⟨F,hFcard,u,?_⟩
  intro Y hY
  let : Infinite B := aleph0_le_mk_iff.mp (hκ.le.trans_eq hcard.symm)
  let f : ℕ ↪ B := Infinite.natEmbedding B
  let Z : Set B := Y ∪ range f
  have hZ := le_antisymm (le_aleph0_iff_set_countable.mpr (hY.union (countable_range f)))
    (aleph0_le_mk_iff.mpr ((infinite_range_of_injective f.injective).mono subset_union_right).to_subtype)
  obtain ⟨t,ht,htop⟩ := hF ⟨Z,hZ⟩
  refine ⟨⟨t,ht⟩,?_⟩
  rw [← hu ⟨t,ht⟩]
  exact subset_union_left.trans htop

/-- The data of a single actual reader channel. This is the combinatorial
part of the global book's ReaderChunk, before scheduling any jobs. -/
structure BlockReaderData (B A : Set SIndex) where
  contained : A ⊆ B
  Rows : Type
  read : Rows → ℕ → SIndex
  inside : ∀ r, range (read r) ⊆ B
  cover : ∀ Y : Set SIndex, Y.Countable → Y ⊆ B → ∃ r, Y ⊆ range (read r)
  anchor : Rows → SIndex
  readBound : ∀ r n, read r n ≤ anchor r
  slotCard : boundingNumber ≤ #A
  rowCard : #Rows ≤ #A
  anchorSmall : ∀ r, #↑(A ∩ Iic (anchor r) : Set SIndex) < #A

/-- A single full-cardinality channel in the later plank carries all
countable readers of the completed prefix through that plank. The slots
are bounded chronologically by the plank, never by a guessed future cut. -/
theorem blockReader_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0})
    {κ : Cardinal} (P : Planks (univ : Set SIndex) κ)
    (hs : R0.splittingNumber = Order.succ κ)
    (hb : boundingNumber ≤ κ) (hc : ℵ₀ < κ.ord.cof)
    (j : P.roots) {A : Set SIndex} (hA : A ⊆ P.slab j.val) (hAc : #A = κ) :
    Nonempty (BlockReaderData (BlockPrefix P j) A) := by
  let B := BlockPrefix P j
  have hκ := aleph0_lt_boundingNumber.trans_le hb
  obtain ⟨T,hT,v,hv⟩ := reader_sequences_on_set no B
    (blockPrefix_card P hs hκ.le j) hκ hc
  let u (t : T) (n : ℕ) := (v t n).val
  have hu (t : T) : range (u t) ⊆ B := range_subset_iff.mpr fun n => (v t n).property
  have cover (Y : Set SIndex) (hY : Y.Countable) (hy : Y ⊆ B) :
      ∃ t, Y ⊆ range (u t) := by
    obtain ⟨t,ht⟩ := hv (Subtype.val ⁻¹' Y) (hY.preimage Subtype.val_injective)
    refine ⟨t,fun x hx => ?_⟩
    obtain ⟨n,hn⟩ := ht (show (⟨x,hy hx⟩ : B) ∈ Subtype.val ⁻¹' Y from hx)
    exact ⟨n,congrArg Subtype.val hn⟩
  have hslabcf : ℵ₀ < Order.cof (P.slab j.val) := by
    rw [← Ordinal.cof_type,initialOrder_type (P.full j.val j.property)]
    exact hc
  have anchors (t : T) : ∃ a : P.slab j.val, ∀ n, u t n ≤ a.val := by
    let Y : Set (P.slab j.val) := Subtype.val ⁻¹' range (u t)
    obtain ⟨a,ha⟩ := countable_bound_in_section hslabcf Y
      ((countable_range _).preimage Subtype.val_injective)
    refine ⟨a,fun n => ?_⟩
    rcases hu t (mem_range_self n) with he | he
    · exact he.le.trans (P.ge j.val j.property a.val a.property)
    · exact (ha ⟨u t n,he⟩ (mem_range_self n)).le
  choose a ha using anchors
  have slotsmall (t : T) : #↑(A ∩ Iic (a t).val : Set SIndex) < #A := by
    have sub : A ∩ Iic (a t).val ⊆ insert (a t).val (P.slab j.val ∩ Iio (a t).val) := by
      rintro x ⟨hx,l⟩
      rcases (show x ≤ (a t).val from l).eq_or_lt with eq | lt
      · exact Or.inl eq
      · exact Or.inr ⟨hA hx,lt⟩
    rw [hAc]
    exact (mk_le_mk_of_subset sub).trans_lt (mk_insert_le.trans_lt
      (add_lt_of_lt hκ.le ((P.full j.val j.property).2 _ (a t).property)
        (one_lt_aleph0.trans hκ)))
  exact ⟨⟨hA.trans subset_union_right,T,u,hu,cover,fun t => (a t).val,ha,
    hb.trans_eq hAc.symm,hT.trans_eq hAc.symm,slotsmall⟩⟩

/-- Split a full-cardinality infinite plank into finitely many disjoint
channels of the same cardinal. One channel can serve readers and the
others can serve the independent base/detector jobs. -/
theorem finite_channels (A : Set SIndex) (hA : ℵ₀ ≤ #A) (n : ℕ) :
    ∃ channels : Fin n → Set SIndex,
      (∀ i, channels i ⊆ A ∧ #(channels i) = #A) ∧
      ∀ i j, i ≠ j → Disjoint (channels i) (channels j) := by
  have hprod : #(Fin n × A) ≤ #A := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_fin]
    exact (mul_le_mul' ((natCast_lt_aleph0 (n := n)).le.trans hA) le_rfl).trans_eq (mul_eq_self hA)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hprod
  let f (i : Fin n) (x : A) : SIndex := (e (i,x)).val
  refine ⟨fun i => range (f i),fun i => ⟨range_subset_iff.mpr fun x => (e (i,x)).property,?_⟩,?_⟩
  · exact mk_range_eq _ (fun x y h => congrArg Prod.snd (e.injective (Subtype.ext h)))
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x,rfl⟩ ⟨y,hy⟩
    exact hij (congrArg Prod.fst (e.injective (Subtype.ext hy.symm)))

/-- Reserve three independent channels in every actual plank. The
reader data uses channel zero; both other channels remain available. -/
theorem blocks_with_reader_channels (no : ¬ HasInnerMeasurable.{0})
    {κ : Cardinal} (P : Planks (univ : Set SIndex) κ)
    (hs : R0.splittingNumber = Order.succ κ)
    (hb : boundingNumber ≤ κ) (hc : ℵ₀ < κ.ord.cof) :
    ∃ channel : P.roots → Fin 3 → Set SIndex,
      (∀ j i, channel j i ⊆ P.slab j.val ∧ #(channel j i) = κ) ∧
      (∀ j k i l, (j,i) ≠ (k,l) → Disjoint (channel j i) (channel k l)) ∧
      ∀ j, Nonempty (BlockReaderData (BlockPrefix P j) (channel j 0)) := by
  have inf (j : P.roots) : ℵ₀ ≤ #(P.slab j.val) :=
    (aleph0_lt_boundingNumber.le.trans hb).trans_eq (P.full j.val j.property).1.symm
  choose channel good sep using fun j : P.roots => finite_channels (P.slab j.val) (inf j) 3
  have gd (j : P.roots) (i : Fin 3) : channel j i ⊆ P.slab j.val ∧ #(channel j i) = κ :=
    ⟨(good j i).1,(good j i).2.trans (P.full j.val j.property).1⟩
  refine ⟨channel,gd,?_ ,fun j => blockReader_of_noInnerMeasurable no P hs hb hc j
    (gd j 0).1 (gd j 0).2⟩
  intro j k i l h
  by_cases e : j = k
  · subst k
    exact sep j i l fun il => h (Prod.ext rfl il)
  · rw [Set.disjoint_left]
    intro x hx hy
    exact e (Subtype.ext (P.unique j.property k.property ((gd j i).1 hx) ((gd k l).1 hy)))

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.initialOrder_type
#print axioms Formalizations.MeetingMADInner.countable_reuse_at_limit
#print axioms Formalizations.MeetingMADInner.blockPrefix_card
#print axioms Formalizations.MeetingMADInner.blockPrefix_reuse_at_root
#print axioms Formalizations.MeetingMADInner.reader_sequences_on_set
#print axioms Formalizations.MeetingMADInner.blockReader_of_noInnerMeasurable

#print axioms Formalizations.MeetingMADInner.finite_channels
#print axioms Formalizations.MeetingMADInner.blocks_with_reader_channels
