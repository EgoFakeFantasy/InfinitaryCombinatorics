import InfinitaryCombinatorics.Invariants.Independence
import InfinitaryCombinatorics.Invariants.TowerSelection

/-!
# Coding families of size less than 𝔭 by reals

Finite Boolean combinations of distinct independent sets are infinite.
An ordinary pseudointersection records a full assignment of fewer than
𝔭 bits. Consequently the collection of all subfamilies of size below
𝔭 of a given family of size at most 𝔠 still has size at most 𝔠.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

theorem two_power_le_continuum_of_lt_p {κ : Cardinal.{0}}
    (h : κ < pseudoIntersectionNumber) : 2 ^ κ ≤ 𝔠 := by
  classical
  let I := κ.ord.ToType
  have eq : #I = κ := mk_ord_toType _
  have bound : #I < pseudoIntersectionNumber := eq.trans_lt h
  cases isEmpty_or_nonempty I with
  | inl e =>
    rw [← eq,mk_eq_zero_iff.mpr e,power_zero]
    exact one_le_aleph0.trans aleph0_le_continuum
  | inr e =>
    obtain ⟨F,ind,card⟩ := PaperLib.exists_isIndependentFamily_card_two_pow ℕ
    rw [mk_nat,two_power_aleph0] at card
    have top := pseudo_bounds.2.trans (splittingNumber_le_continuum.trans_eq two_power_aleph0)
    obtain ⟨g⟩ : Nonempty (I ↪ F) := (bound.le.trans top).trans_eq card.symm
    let f (i : I) := (g i).val
    have inj : Function.Injective f := Subtype.val_injective.comp g.injective
    have sub : range f ⊆ F := range_subset_iff.mpr fun i => (g i).property
    let T (s : Set I) (i : I) := if i ∈ s then f i else (f i)ᶜ
    have many (s : Set I) (u : Finset I) : {x | ∀ i ∈ u, x ∈ T s i}.Infinite := by
      let a := u.filter (· ∈ s)
      let b := u.filter (· ∉ s)
      have dis : Disjoint a b := Finset.disjoint_left.mpr fun i ha hb =>
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
      have num := ind.card_biInter_compl_of_injective inj sub dis
      apply (aleph0_le_mk_set.mp (num.trans mk_nat).ge).mono
      rintro x ⟨pos,neg⟩ i hi
      unfold T
      split
      · exact mem_iInter₂.mp pos i (Finset.mem_filter.mpr ⟨hi,by assumption⟩)
      · exact mem_iInter₂.mp neg i (Finset.mem_filter.mpr ⟨hi,by assumption⟩)
    choose B inf almost using fun s => FiniteSelection.countable_centered bound (T s) (many s)
    have dec (s : Set I) (i : I) : i ∈ s ↔ AlmostSubset (B s) (f i) := by
      have ht := almost s i
      unfold T at ht
      split at ht
      · exact iff_of_true ‹_› ht
      · refine iff_of_false ‹_› (fun hb => ?_)
        obtain ⟨_,a,b⟩ := ((hb.inter ht).infinite (inf s)).nonempty
        exact b a
    have one : Function.Injective B := by
      intro s t st
      ext i
      rw [dec,dec,st]
    simpa only [mk_set,mk_nat,eq,two_power_aleph0] using mk_le_of_injective one

theorem continuum_powerlt_p :
    (𝔠 : Cardinal.{0}) ^< pseudoIntersectionNumber = 𝔠 := by
  refine le_antisymm (powerlt_le.mpr ?_) ?_
  · intro κ h
    rw [← two_power_aleph0,← power_mul]
    have high := aleph0_lt_aleph_one.trans_le pseudo_bounds.1
    exact two_power_le_continuum_of_lt_p (mul_lt_of_lt high.le high h)
  · simpa only [power_one] using le_powerlt (𝔠 : Cardinal.{0})
      (one_lt_aleph0.trans (aleph0_lt_aleph_one.trans_le pseudo_bounds.1))

theorem small_subfamilies_le_continuum {X : Type} (h : #X ≤ 𝔠) :
    #{S : Set X | #S < pseudoIntersectionNumber} ≤ 𝔠 := by
  let I := pseudoIntersectionNumber.ord.ToType
  let C (i : I) := range (fun f : Iio i → X => range f)
  have sub : {S : Set X | #S < pseudoIntersectionNumber} ⊆ ⋃ i, C i := by
    intro S hs
    obtain ⟨i,ord⟩ := Ordinal.typein_surj ((· < ·) : I → I → Prop)
      ((ord_lt_ord.mpr hs).trans_eq (Ordinal.type_toType _).symm)
    have num : #(Iio i) = #S := (congrArg Ordinal.card ord).trans (card_ord _)
    obtain ⟨g⟩ := Cardinal.eq.mp num
    refine mem_iUnion.mpr ⟨i,fun x => (g x).val,?_⟩
    ext x
    exact ⟨fun ⟨i,e⟩ => e ▸ (g i).property,fun a => ⟨g.symm ⟨x,a⟩,by simp⟩⟩
  have num : #I ≤ 𝔠 := (mk_ord_toType _).le.trans
    (pseudo_bounds.2.trans (splittingNumber_le_continuum.trans_eq two_power_aleph0))
  have each (i) : #(C i) ≤ 𝔠 := by
    apply mk_range_le.trans
    rw [mk_arrow,lift_id,lift_id]
    exact (power_le_power_right h).trans ((le_powerlt 𝔠
      (show #(Iio i) < pseudoIntersectionNumber from lt_ord.mp
        (Ordinal.typein_lt_self i))).trans_eq continuum_powerlt_p)
  exact (mk_le_mk_of_subset sub).trans ((mk_iUnion_le_sum_mk.trans
    (sum_le_sum _ (fun _ : I => 𝔠) each)).trans ((sum_const' _ _).trans_le
      ((mul_le_mul' num le_rfl).trans_eq (mul_eq_self aleph0_le_continuum))))

end InfinitaryCombinatorics.Invariants
