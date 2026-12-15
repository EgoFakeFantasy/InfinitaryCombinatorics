import InfinitaryCombinatorics.MAD.OrdinalMasks

/-!
# Countable covers and hitting masks below the first limit aleph

The countable covering argument needed for Guzmán, Lemma 24
and Corollary 27. At a successor, the countable set of ranks is
bounded because each earlier interval has size at most the previous
cardinal. There is no countable-cofinality cardinal arithmetic
assumption.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal

private theorem successor_bound {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) {V : Set SIndex}
    (rank : V ↪ (Order.succ κ).ord.ToType) {Y : Set SIndex}
    (sub : Y ⊆ V) (c : Y.Countable) :
    ∃ i, ∀ x : Y, rank ⟨x.val,sub x.property⟩ < i := by
  let r := fun x : Y => rank ⟨x.val,sub x.property⟩
  have lo (x : Y) : #(Iic (r x)) ≤ κ := by
    have v : #(Iio (r x)) ≤ κ := Order.lt_succ_iff.mp
      (lt_ord.mp (Ordinal.typein_lt_self (r x)))
    have e : Iic (r x) ⊆ insert (r x) (Iio (r x)) := by
      intro t m
      exact (le_iff_eq_or_lt.mp m)
    exact ((mk_le_mk_of_subset e).trans mk_insert_le).trans
      ((add_le_add_left v 1).trans_eq (Cardinal.add_eq_left h (one_lt_aleph0.le.trans h)))
  by_contra! no
  have t : Set.univ ⊆ ⋃ x, Iic (r x) := by
    intro i _
    obtain ⟨x,e⟩ := no i
    exact mem_iUnion.mpr ⟨x,e⟩
  have w := (mk_le_mk_of_subset t).trans
    (union_bound h ((le_aleph0_iff_set_countable.mpr c).trans h) _ lo)
  rw [mk_univ,mk_ord_toType] at w
  exact (Order.lt_succ κ).not_ge w

def CountableCover (W : Set SIndex) (κ : Cardinal.{0}) : Prop :=
  ∃ Q : Set (Set SIndex), #Q ≤ κ ∧ (∀ Z ∈ Q, Z ⊆ W ∧ Z.Countable) ∧
    ∀ Y ⊆ W, Y.Countable → ∃ Z ∈ Q, Y ⊆ Z

theorem countable_cover_masks {W : Set SIndex} (n : ℕ) (h : #W ≤ ℵ_ (n : Ordinal)) :
    CountableCover W (ℵ_ (n : Ordinal)) := by
  induction n generalizing W with
  | zero =>
    rw [Nat.cast_zero,aleph_zero] at h ⊢
    refine ⟨{W},by rw [mk_singleton]; exact one_lt_aleph0.le,?_,
      fun Y s _ => ⟨W,mem_singleton _,s⟩⟩
    rintro _ rfl'
    rw [mem_singleton_iff] at rfl'
    rw [rfl']
    exact ⟨Subset.refl W,le_aleph0_iff_set_countable.mp h⟩
  | succ n ih =>
    rw [Nat.cast_succ,← succ_aleph] at h ⊢
    let κ := ℵ_ (n : Ordinal)
    have lo : ℵ₀ ≤ κ := aleph0_le_aleph _
    obtain ⟨r⟩ := (show Nonempty (W ↪ (Order.succ κ).ord.ToType) from
      h.trans_eq (mk_ord_toType _).symm)
    let part := fun i => Subtype.val '' (r ⁻¹' Iio i)
    have p (i) : #(part i) ≤ κ := by
      refine mk_image_le.trans ?_
      have v : #(Iio i) ≤ κ := Order.lt_succ_iff.mp
        (lt_ord.mp (Ordinal.typein_lt_self i))
      exact (mk_le_of_injective (f := fun t : r ⁻¹' Iio i => (⟨r t.val,t.property⟩ : Iio i))
        (fun _ _ e => Subtype.ext (r.injective (congrArg (fun t : Iio i => t.val) e)))).trans v
    choose Q c m pick using fun i => ih (p i)
    have l := (Order.lt_succ κ).le
    refine ⟨⋃ i, Q i,union_bound (lo.trans l) (mk_ord_toType _).le Q
      (fun i => (c i).trans l),?_,?_⟩
    · intro Z z
      obtain ⟨i,a⟩ := mem_iUnion.mp z
      refine ⟨(m i Z a).1.trans ?_,(m i Z a).2⟩
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    intro Y y g
    obtain ⟨i,b⟩ := successor_bound lo r y g
    obtain ⟨Z,z,e⟩ := pick i Y (fun x t => ⟨⟨x,y t⟩,b ⟨x,t⟩,rfl⟩) g
    exact ⟨Z,mem_iUnion.mpr ⟨i,z⟩,e⟩

theorem finite_aleph_hit {W : Set SIndex} (n : ℕ) (h : #W ≤ ℵ_ (n : Ordinal))
    (b : boundingNumber ≤ ℵ_ (n : Ordinal)) : Hit W (ℵ_ (n : Ordinal)) := by
  obtain ⟨C,c,m,w⟩ := countable_cover_masks n h
  choose Q l s p using fun i : C => countable_hit (m _ i.property).2
  refine ⟨⋃ i, Q i,union_bound (aleph0_le_aleph _) c Q (fun i => (l i).trans b),?_,?_⟩
  · intro T t
    obtain ⟨i,z⟩ := mem_iUnion.mp t
    exact ⟨(s i _ z).1.trans (m _ i.property).1,(s i _ z).2⟩
  intro Y y d
  obtain ⟨g,mg,v⟩ := increasing_sample d
  obtain ⟨Z,z,e⟩ := w _ (v.trans y) (countable_range g)
  obtain ⟨T,t,r⟩ := p ⟨Z,z⟩ _ e (infinite_range_of_injective mg.injective)
  exact ⟨T,mem_iUnion.mpr ⟨_,t⟩,r.mono (inter_subset_inter_right _ v)⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
