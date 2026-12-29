import InfinitaryCombinatorics.PCF.TimedPrefixes

/-!
# From small levels and coherent lists to early approximations

Pack all the levels before choosing any request. Only one short cofinal
row is needed at each request, and its proper accumulation traces can
come from different levels.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal PcfProject
universe u
variable {ν χ : Cardinal.{u}}

/-- On a tail, a given smaller initial ordinal is a permissible length. -/
theorem Timed.length_tail (reg : ν.IsRegular) (lt : χ < ν) :
    ∃ C : Set (Point ν), IsClub C ∧ ∀ γ ∈ C, χ.ord < typeLT (Iio γ) := by
  have below : χ.ord < typeLT (Point ν) := by
    rw [Ordinal.type_toType]
    exact Cardinal.ord_lt_ord.mpr lt
  obtain ⟨y,hy⟩ := Ordinal.typein_surj _ below
  let := Cardinal.noMaxOrder reg.aleph0_le
  obtain ⟨t,ht⟩ := exists_gt y
  exact ⟨Ici t,PcfProject.isClub_Ici _,fun γ hγ =>
    hy.symm.trans_lt ((typein_lt_typein _).mpr (ht.trans_le hγ))⟩

/-- The global table has singleton or empty entries. It works even if
the level holding a cut is different from the point at which it is cut. -/
theorem SmallLevels.early (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    {P : Point ν → Set (Set (Point ν))} (hp : SmallLevels P) :
    ∃ (A : Point ν → Set (Point ν)) (C : Set (Point ν)), IsClub C ∧
      ∀ γ ∈ C, ℵ₀ < Order.cof (Iio γ) →
      ∀ S, ShelahGuessing.CofinalIn S γ → typeLT S < typeLT (Iio γ) →
      (∀ y < γ, y ∈ StrictLimitPoints S → ∃ t < γ, S ∩ Iio y ∈ P t) →
        EarlyApproximation (rankEntries A) γ := by
  obtain ⟨A,_,C,club,read⟩ := hp.pack reg hu (fun _ U => U) (fun _ _ => Subset.rfl)
  refine ⟨A,C,club,?_⟩
  intro γ hγ high S cof short cuts
  refine early_of_cofinal_cuts high cof short ?_
  intro y hy acc
  obtain ⟨t,ht,mem⟩ := cuts y hy acc
  obtain ⟨ξ,hξ,eq⟩ := read γ hγ t ht y hy _ mem
  exact ⟨ξ,hξ,by rw [eq,inter_assoc,inter_self]⟩

/-- A single list works for all short approaches on the club,
without choosing a common order type for their witnesses. -/
theorem SmallLevels.early_of_short (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    {P : Point ν → Set (Set (Point ν))} (hp : SmallLevels P) :
    ∃ (A : Point ν → Set (Point ν)) (C : Set (Point ν)), IsClub C ∧
      ∀ γ ∈ C, ℵ₀ < Order.cof (Iio γ) → ShortApproach P γ →
        EarlyApproximation (rankEntries A) γ := by
  obtain ⟨A,C,club,read⟩ := hp.early reg hu
  refine ⟨A,C,club,?_⟩
  rintro γ hγ high ⟨S,sub,cof,short,cuts⟩
  exact read γ hγ high S ⟨sub,cof⟩ short (fun y hy _ => cuts y hy)

/-- The level at a nonlimit point is irrelevant. At a limit, retain
only the traces below that point, with no coherence demand on the list. -/
theorem early_of_thin_lists (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    {F : Point ν → Set (Set (Point ν))}
    (width : ∀ y ∈ StrictLimitPoints (univ : Set (Point ν)), #(F y) < ν) :
    ∃ (A : Point ν → Set (Point ν)) (C : Set (Point ν)), IsClub C ∧
      ∀ γ ∈ C, ℵ₀ < Order.cof (Iio γ) →
      ∀ S, ShelahGuessing.CofinalIn S γ → typeLT S < typeLT (Iio γ) →
      (∀ y < γ, y ∈ StrictLimitPoints S → S ∩ Iio y ∈ F y) →
        EarlyApproximation (rankEntries A) γ := by
  classical
  let P (y : Point ν) := if y ∈ StrictLimitPoints (univ : Set (Point ν))
    then {U ∈ F y | U ⊆ Iio y} else ∅
  have small : SmallLevels P := by
    intro y
    by_cases hy : y ∈ StrictLimitPoints (univ : Set (Point ν))
    · rw [show P y = {U ∈ F y | U ⊆ Iio y} from ite_eq_left hy]
      exact ⟨(mk_le_mk_of_subset (sep_subset _ _)).trans_lt (width _ hy),fun _ h => h.2⟩
    rw [show P y = ∅ from ite_eq_right hy]
    exact ⟨(mk_lt_aleph0 _).trans hu,fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨A,C,club,read⟩ := small.early reg hu
  refine ⟨A,C,club,?_⟩
  intro γ hγ high S cof short cuts
  refine read γ hγ high S cof short ?_
  intro y hy acc
  have lim := strictLimitPoints_mono (subset_univ S) acc
  refine ⟨y,hy,?_⟩
  rw [show P y = {U ∈ F y | U ⊆ Iio y} from ite_eq_left lim]
  exact ⟨cuts y hy acc,inter_subset_right⟩

/-- Successor specialization of the approximation criterion alone.
The width and order type bounds are exactly those of CoherentLists. -/
theorem early_of_coherent_lists (hc : ℵ₀ ≤ χ) (lists : ShelahGuessing.CoherentLists χ) :
    ∃ (A : Point (Order.succ χ) → Set (Point (Order.succ χ)))
      (C : Set (Point (Order.succ χ))), IsClub C ∧
      ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ → EarlyApproximation (rankEntries A) γ := by
  obtain ⟨F,width,rows⟩ := lists
  have reg := isRegular_succ hc
  have hu := hc.trans_lt (Order.lt_succ χ)
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg hu
  obtain ⟨A,C,hC,read⟩ := early_of_thin_lists reg hu (F := F)
    (fun y hy => (width y hy).1.trans_lt (Order.lt_succ χ))
  obtain ⟨D,hD,tail⟩ := Timed.length_tail reg (Order.lt_succ χ)
  refine ⟨A,_,hC.inter hn hD,?_⟩
  rintro γ ⟨hγ,hγ'⟩ cf
  obtain ⟨S,club,ord,cuts⟩ := rows γ cf
  exact read γ hγ (aleph0_lt_aleph_one.trans_eq cf.symm) S ⟨club.1,club.2.1⟩
    (ord.trans_lt (tail γ hγ')) cuts

theorem early_of_weak_square (hc : ℵ₀ ≤ χ) (square : WeakSquare χ) :
    ∃ (A : Point (Order.succ χ) → Set (Point (Order.succ χ)))
      (C : Set (Point (Order.succ χ))), IsClub C ∧
      ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ → EarlyApproximation (rankEntries A) γ :=
  early_of_coherent_lists hc (ShelahGuessing.CoherentLists.of_weakSquare square)

end InfinitaryCombinatorics.PCF
