import InfinitaryCombinatorics.PCF.GuessingMeeting
import InfinitaryCombinatorics.PCF.MeetingObstruction
import InfinitaryCombinatorics.Principles.ShelahGuessing.Global

/-!
# The first cardinal without an ordinary meeting family

Outside cofinality ℵ₁ every test has an uncountable bounded subset.
Consequently the first failure lies at a singular cardinal of cofinality
ℵ₁. It also requires a jump of countable covering strictly below it.
-/

namespace InfinitaryCombinatorics.ShelahGuessing
open Set Cardinal Ordinal
universe u
variable {μ : Cardinal.{u}}

/-- No regularity of μ is needed. Thin to order type ω₁ before testing
cofinality, since the original set may have another order type. -/
theorem meeting_of_other_cofinality (big : ℵ₁ ≤ μ) (cf : μ.ord.cof ≠ ℵ₁)
    (below : ∀ ρ, ℵ₁ ≤ ρ → ρ < μ → H ℵ₁ ρ) : H ℵ₁ μ := by
  choose F num hit using on_initial_segments below
  have size : #(⋃ x, F x) ≤ μ := union_le (aleph0_lt_aleph_one.le.trans big)
    (mk_ord_toType _).le fun x => (num x).trans (size_below _).le
  refine ⟨{t ∈ ⋃ x, F x | #t = ℵ₀},(mk_le_mk_of_subset (sep_subset _ _)).trans size,
    fun _ m => m.2,?_⟩
  intro X hX
  let I := Point (ℵ₁ : Cardinal.{u})
  have le : typeLT I ≤ typeLT X :=
    (type_toType _).trans_le ((ord_le_ord.mpr hX.ge).trans (ord_le_type _))
  obtain ⟨e⟩ := type_le_iff'.mp le
  let f (i : I) := (e i).val
  have mono : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  have bounded : ¬ IsCofinal (range f) := fun co => cf
    ((cof_toType _).symm.trans ((Order.cof_congr_of_strictMono mono co).symm.trans
      ((cof_toType _).trans isRegular_aleph_one.cof_ord)))
  obtain ⟨x,hx⟩ := not_isCofinal_iff.mp bounded
  have sub : range f ⊆ Iio x := fun _ m => hx _ m
  have into : range f ⊆ X := range_subset_iff.mpr (fun i => (e i).property)
  have eq : #(range f) = ℵ₁ := (mk_range_eq f mono.injective).trans (mk_ord_toType _)
  obtain ⟨t,m,large⟩ := (hit x).hit _ sub eq.ge
  have small := ((hit x).shape t m).2
  have many := large.trans (mk_le_mk_of_subset (inter_subset_inter_right _ into))
  exact ⟨t,⟨mem_iUnion.mpr ⟨x,m⟩,le_antisymm small
    (many.trans (mk_le_mk_of_subset inter_subset_left))⟩,
    le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans small) many⟩

end InfinitaryCombinatorics.ShelahGuessing

namespace InfinitaryCombinatorics.PCF
open Cardinal
open ShelahGuessing (H G Pr)
universe u
variable {χ μ κ : Cardinal.{u}}

/-- A smaller singular base whose countable covering number exceeds χ. -/
def LowerCoverGap (χ : Cardinal.{u}) : Prop :=
  ∃ ρ < χ, ρ.IsSingular ∧ ρ.ord.cof = ℵ₀ ∧ χ < countableCof ρ

/-- At uncountable cofinality, absence of a lower gap gives the
stronger inclusion-cofinal version of the successor tables. -/
theorem early_of_no_lower_gap (high : ℵ₀ < χ.ord.cof) (ok : ¬ LowerCoverGap χ) :
    EarlyCofinalTables (Order.succ χ) := by
  have big := high.trans_le (Ordinal.cof_ord_le χ)
  apply (early_cofinal_tables_iff_singular (isRegular_succ big.le)
    ((aleph_one_le_iff.mpr big).trans_lt (Order.lt_succ χ))).mpr
  intro ρ lt hs cf
  have low : ρ < χ := (Order.lt_succ_iff.mp lt).lt_of_ne fun eq =>
    high.ne' ((congrArg (fun t : Cardinal.{u} => t.ord.cof) eq.symm).trans cf)
  exact Order.lt_succ_iff.mpr (le_of_not_gt fun jump => ok ⟨ρ,low,hs,cf,jump⟩)

theorem g_of_no_lower_gap (high : ℵ₀ < χ.ord.cof) (ok : ¬ LowerCoverGap χ) :
    G χ := timedG_succ.mp (early_of_no_lower_gap high ok).timedG

/-- The same least height witnesses failure of H, G and Pr. The
minimality assertion concerns H. -/
theorem first_nonmeeting (big : ℵ₁ ≤ μ) (fail : ¬ H ℵ₁ μ) :
    ∃ χ ≤ μ, χ.IsSingular ∧ χ.ord.cof = ℵ₁ ∧ LowerCoverGap χ ∧
      (∀ ρ, ℵ₁ ≤ ρ → ρ < χ → H ℵ₁ ρ) ∧ ¬ H ℵ₁ χ ∧ ¬ G χ ∧ ¬ Pr (Order.succ χ) ℵ₁ := by
  let bad := {χ : Cardinal.{u} | ℵ₁ ≤ χ ∧ ¬ H ℵ₁ χ}
  obtain ⟨χ,⟨lo,miss⟩,least⟩ := wellFounded_lt.has_min bad ⟨μ,big,fail⟩
  have le : χ ≤ μ := le_of_not_gt (least μ ⟨big,fail⟩)
  have smaller (ρ) (hr : ℵ₁ ≤ ρ) (lt : ρ < χ) : H ℵ₁ ρ :=
    not_not.mp fun no => least ρ ⟨hr,no⟩ lt
  have cf : χ.ord.cof = ℵ₁ := by
    by_contra ne
    exact miss (ShelahGuessing.meeting_of_other_cofinality lo ne smaller)
  obtain ⟨ρ,lt,sing,count,jump,_⟩ := first_gap_of_not_meeting lo miss
  have high : ℵ₁ < χ :=
    (aleph_lt_aleph.mpr Ordinal.one_lt_omega0).trans_le (sing.aleph_omega0_le.trans lt.le)
  have hs : χ.IsSingular := ⟨aleph0_lt_aleph_one.le.trans lo,(cf.trans_lt high).ne⟩
  exact ⟨χ,le,hs,cf,⟨ρ,lt,sing,count,jump⟩,smaller,miss,fun g => miss (g.meeting lo),
    fun pr => miss pr.meeting⟩

theorem meeting_of_critical_points (big : ℵ₁ ≤ μ)
    (good : ∀ χ ≤ μ, χ.IsSingular → χ.ord.cof = ℵ₁ → LowerCoverGap χ → H ℵ₁ χ) :
    H ℵ₁ μ := by
  by_contra miss
  obtain ⟨χ,le,hs,cf,gap,_,bad,_⟩ := first_nonmeeting big miss
  exact bad (good χ le hs cf gap)

/-- For longer tests, only earlier successors of singulars of
cofinality ℵ₁ with a lower covering gap need to be checked. -/
theorem pr_of_critical_guesses (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof)
    (good : ∀ χ < μ, χ.IsSingular → χ.ord.cof = ℵ₁ → LowerCoverGap χ → G χ) :
    Pr μ κ := by
  refine ShelahGuessing.pr_of_meeting aleph0_lt_aleph_one.le hk hm hc ?_
  intro ρ hr lt
  refine meeting_of_critical_points hr ?_
  intro χ le hs cf gap
  exact (good χ (le.trans_lt lt) hs cf gap).meeting (cf.symm.trans_le hs.cof_ord_lt.le)

end InfinitaryCombinatorics.PCF
