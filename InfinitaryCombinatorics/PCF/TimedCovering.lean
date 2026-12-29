import InfinitaryCombinatorics.PCF.ShelahGuessingCover
import InfinitaryCombinatorics.PCF.TimedApproachability

/-!
# Inclusion-cofinal tables available before a point

At each point of uncountable cofinality on a club, all countable
subsets are covered by earlier tables lying entirely below the point.
For regular ν above ℵ₁ this is equivalent to a strict local bound on
the inclusion cofinalities. Neither direction uses approachability.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal PcfProject
universe u
variable {ν ρ M χ : Cardinal.{u}}

/-- Earlier tables of size exactly ℵ₀ cover even the finite subsets.
Both the index and every member of the selected table must be below γ. -/
def EarlyCofinalTables (ν : Cardinal.{u}) : Prop :=
  ∃ (D : Point ν → Set (Point ν)) (C : Set (Point ν)),
    (∀ i, #(D i) = ℵ₀) ∧ IsClub C ∧
    ∀ γ ∈ C, ℵ₀ < Order.cof (Iio γ) →
      ∀ A ⊆ Iio γ, A.Countable → ∃ i < γ, D i ⊆ Iio γ ∧ A ⊆ D i

theorem EarlyCofinalTables.timedG (h : EarlyCofinalTables ν) : TimedG ν := by
  obtain ⟨D,C,card,club,cover⟩ := h
  refine ⟨D,C,card,club,?_⟩
  intro γ hγ cf w cof ord
  obtain ⟨x,_,eq⟩ := ShelahGuessing.first_segment
    (aleph0_lt_aleph_one.trans_eq (ShelahGuessing.size_of_type ord).symm)
  have cnt := le_aleph0_iff_set_countable.mp eq.le
  obtain ⟨i,hi,_,sub⟩ := cover γ hγ (aleph0_lt_aleph_one.trans_eq cf.symm) (w ∩ Iio x)
    (inter_subset_left.trans cof.1) cnt
  exact ⟨i,hi,le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans_eq (card i))
    (eq.ge.trans (mk_le_mk_of_subset (subset_inter sub inter_subset_left)))⟩

theorem EarlyCofinalTables.weak (h : EarlyCofinalTables (Order.succ χ)) :
    ShelahGuessing.W χ := by
  obtain ⟨D,C,card,club,cover⟩ := h
  refine ⟨D,C,card,club,?_⟩
  intro γ hγ cf
  have large := aleph0_lt_aleph_one.trans_eq cf.symm
  refine ⟨Iio γ,(ShelahGuessing.cofinalIn_iff large.le).mpr
    ⟨Subset.rfl,fun x => ⟨x,x.property,le_rfl⟩⟩,?_⟩
  exact fun A sub eq => cover γ hγ large A sub (le_aleph0_iff_set_countable.mp eq.le)

theorem countableCof_le_iff_cover (hr : ℵ₀ ≤ ρ) :
    countableCof ρ ≤ M ↔ CoverBound (Point ρ) ℵ₀ ℵ₀ 2 M := by
  rw [countableCof,fixedSets_cof le_rfl (hr.trans_eq (mk_ord_toType _).symm)]
  have least := covSize_spec (X := Point ρ) (κ := ℵ₀) le_rfl one_lt_two
  exact ⟨fun le => CoverBound.enlarge least.1 le,fun cov => least.2 cov⟩

/-- Transfer the cardinal bound to a subset of an arbitrary type.
Intersecting the blocks with s retains the location of the table. -/
theorem countable_tables_on {X : Type u} (hu : ℵ₀ < ν) (s : Set X)
    (bound : ℵ₀ < #s → countableCof #s < ν) :
    ∃ F : Set (Set X), #F < ν ∧ (∀ t ∈ F, t ⊆ s ∧ #t ≤ ℵ₀) ∧
      ∀ A ⊆ s, #A ≤ ℵ₀ → ∃ t ∈ F, A ⊆ t := by
  rcases le_or_gt #s ℵ₀ with small | big
  · refine ⟨{s},(mk_singleton _).trans_lt (one_lt_aleph0.trans hu),?_,
      fun _ sub _ => ⟨s,mem_singleton _,sub⟩⟩
    intro t ht
    rw [mem_singleton_iff.mp ht]
    exact ⟨Subset.rfl,small⟩
  have cov : CoverBound s ℵ₀ ℵ₀ 2 (countableCof #s) :=
    ((countableCof_le_iff_cover big.le).mp le_rfl).pullback (mk_ord_toType _).ge
  obtain ⟨P,num,sizes,hit⟩ := cov.within le_rfl big.le
  refine ⟨(fun t => t ∩ s) '' P,mk_image_le.trans_lt (num.trans_lt (bound big)),?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨inter_subset_right,(mk_le_mk_of_subset inter_subset_left).trans (sizes _ ht)⟩
  intro A sub cnt
  obtain ⟨t,ht,inc⟩ := hit A sub cnt
  exact ⟨_,mem_image_of_mem _ ht,subset_inter inc sub⟩

/-- Construct one enumeration for all initial segments. At any
requested point, pad the target to size ℵ₀ before bounding it. -/
theorem early_cofinal_tables (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    (bound : ∀ ρ < ν, ℵ₀ < ρ → countableCof ρ < ν) : EarlyCofinalTables ν := by
  choose F num sizes hit using fun x : Point ν =>
    countable_tables_on hu (Iio x) (bound _ (initial_small x))
  obtain ⟨D,C,card,club,early⟩ := ShelahGuessing.enumerate_lists reg hu F num
  refine ⟨D,C,card,club,?_⟩
  intro γ hγ high A sub cnt
  obtain ⟨U,inU,eq,inc⟩ := ShelahGuessing.extend_countable sub cnt.le_aleph0
    (high.le.trans (Order.cof_le_cardinalMk _))
  have cof : ShelahGuessing.CofinalIn (Iio γ) γ :=
    (ShelahGuessing.cofinalIn_iff high.le).mpr ⟨Subset.rfl,fun x => ⟨x,x.property,le_rfl⟩⟩
  obtain ⟨y,hy,bd⟩ := cof.bound inU (eq.trans_lt high)
  obtain ⟨t,ht,left⟩ := hit y U bd eq.le
  obtain ⟨right,small⟩ := sizes y _ ht
  have exactSize := le_antisymm small (eq.ge.trans (mk_le_mk_of_subset left))
  obtain ⟨i,hi,rfl⟩ := early γ hγ y hy t ht exactSize
  exact ⟨i,hi,right.trans (Iio_subset_Iio hy.le),inc.trans left⟩

/-- Read a small inclusion-cofinal family at a point of cofinality ℵ₁
above the prescribed initial ordinal. -/
theorem EarlyCofinalTables.bound (h : EarlyCofinalTables ν)
    (reg : ν.IsRegular) (high : ℵ₁ < ν) (lt : ρ < ν) (big : ℵ₀ < ρ) :
    countableCof ρ < ν := by
  obtain ⟨D,C,card,club,cover⟩ := h
  obtain ⟨B,hB,tail⟩ := Timed.length_tail reg lt
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg
    (aleph0_lt_aleph_one.trans high)
  have inter := club.inter hn hB
  obtain ⟨γ,cf,lim⟩ := club_cof_point isRegular_aleph_one reg high inter
  obtain ⟨hγ,hγ'⟩ := strictLimitPoints_subset_of_dirSupClosed inter.dirSupClosed lim
  have lower : ρ ≤ #(Iio γ) := Cardinal.ord_le.mp (tail γ hγ').le
  let part (i : Iio γ) := (Subtype.val : Iio γ → Point ν) ⁻¹' D i.val
  have cov : CoverBound (Iio γ) ℵ₀ ℵ₀ 2 #(Iio γ) := by
    refine (cover_iff_blocks le_rfl (big.le.trans lower)).mpr ⟨range part,mk_range_le,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (mk_preimage_of_injective (Subtype.val : Iio γ → Point ν)
        (D i.val) Subtype.val_injective).trans_eq (card i.val)
    intro S size
    have cnt := le_aleph0_iff_set_countable.mp size
    obtain ⟨i,hi,_,inc⟩ := cover γ hγ (aleph0_lt_aleph_one.trans_eq cf.symm) _
      (Subtype.coe_image_subset (Iio γ) S) (cnt.image _)
    exact ⟨_,mem_range_self (⟨i,hi⟩ : Iio γ),fun x hx => inc (mem_image_of_mem _ hx)⟩
  exact ((countableCof_le_iff_cover big.le).mpr
    (cov.pullback ((mk_ord_toType _).trans_le lower))).trans_lt (initial_small γ)

theorem early_cofinal_tables_iff (reg : ν.IsRegular) (high : ℵ₁ < ν) :
    EarlyCofinalTables ν ↔ ∀ ρ < ν, ℵ₀ < ρ → countableCof ρ < ν :=
  ⟨fun h _ lt big => h.bound reg high lt big,
    early_cofinal_tables reg (aleph0_lt_aleph_one.trans high)⟩

end InfinitaryCombinatorics.PCF
