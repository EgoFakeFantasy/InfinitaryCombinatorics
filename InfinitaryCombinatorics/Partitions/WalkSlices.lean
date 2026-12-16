import InfinitaryCombinatorics.Partitions.WalkColoring
import InfinitaryCombinatorics.Partitions.BracketExamples

/-! Testing a colouring on smaller sets. Every subset of size at least κ
in a larger regular cardinal contains an increasing κ-sequence. Its supremum
has cofinality κ. Consequently one may test the colouring locally at all
such points, using only cofinal sets below them. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal PCF
universe u v
variable {κ τ : Cardinal.{u}} {K : Type v}

theorem increasing_slice (hk : κ.IsRegular) (hr : τ.IsRegular) (lt : κ < τ)
    {s : Set (Point τ)} (hs : κ ≤ #s) :
    ∃ d ∈ CofinalityPoints (Point τ) κ, ∃ g : Point κ → Point τ, StrictMono g ∧
      range g ⊆ s ∧ range g ⊆ Iio d ∧ d ∈ PcfProject.StrictLimitPoints (range g) := by
  have emb : typeLT (Point κ) ≤ typeLT s := by
    exact (type_toType κ.ord).le.trans ((ord_le_ord.mpr hs).trans (ord_le_type _))
  obtain ⟨f⟩ := type_le_iff'.mp emb
  let g (i : Point κ) := (f i).val
  have mono : StrictMono g := fun _ _ h => f.map_rel_iff.mpr h
  let := point_nonempty hk
  let := point_nonempty hr
  let := WellFoundedLT.toOrderBot (Point τ)
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point τ)
  obtain ⟨b,hb⟩ := strict_bound hr ((mk_ord_toType _).trans_lt lt) g
  have bd : BddAbove (range g) := ⟨b,forall_mem_range.mpr (fun i => (hb i).le)⟩
  obtain ⟨below,cof⟩ := sup_cofinality hk mono bd
  have lim : sSup (range g) ∈ PcfProject.StrictLimitPoints (range g) := by
    refine ⟨⟨_,below (Classical.arbitrary _)⟩,fun x hx => ?_⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (lt_csSup_iff bd (range_nonempty g)).mp hx
    exact ⟨_,mem_range_self i,hi,below i⟩
  exact ⟨_,⟨PcfProject.strictLimitPoints_mono (subset_univ _) lim,cof⟩,g,mono,
    range_subset_iff.mpr (fun i => (f i).property),range_subset_iff.mpr below,lim⟩

/-- The same colouring is tested at every point. The test is on the
original pairs, so thinning the domain never changes the underlying walks. -/
theorem allColors_iff_slices (hk : κ.IsRegular) (hr : τ.IsRegular) (lt : κ < τ)
    {c : PairColoring (Point τ) K} :
    AllColors c κ ↔ ∀ d ∈ CofinalityPoints (Point τ) κ, ∀ a : Set (Point τ),
      a ⊆ Iio d → d ∈ PcfProject.StrictLimitPoints a → c.colorsOn a = Set.univ := by
  rw [allColors_iff_large]
  constructor
  · intro h d hd a sub lim
    let f (x : a) : Iio d := ⟨x,sub x.property⟩
    have cof : IsCofinal (range f) := by
      intro i
      obtain ⟨x,hx,ix,_⟩ := lim.2 i i.property
      exact ⟨_,mem_range_self (⟨x,hx⟩ : a),ix.le⟩
    exact h a (hd.2.ge.trans ((Order.cof_le cof).trans mk_range_le))
  intro h s hs
  obtain ⟨d,hd,g,_,sub,bd,lim⟩ := increasing_slice hk hr lt hs
  exact Set.Subset.antisymm (subset_univ _) ((h d hd _ bd lim) ▸ c.colorsOn_mono sub :
    Set.univ ⊆ c.colorsOn s)

/-- In particular the ω₂ test with countable colours is local at
cofinality-ω₁ points, with no stationarity requirement on the input. -/
theorem omegaTwo_countable_iff :
    ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ ↔
      ∃ c : PairColoring (Point (Order.succ (ℵ₁ : Cardinal.{0}))) ℕ,
        ∀ d ∈ CofinalityPoints (Point (Order.succ (ℵ₁ : Cardinal.{0}))) ℵ₁, ∀ a : Set (Point (Order.succ (ℵ₁ : Cardinal.{0}))),
          a ⊆ Iio d → d ∈ PcfProject.StrictLimitPoints a → c.colorsOn a = Set.univ := by
  rw [bracketArrow_iff (mk_ord_toType _) mk_nat,not_pairBracket_iff]
  exact exists_congr fun _ => allColors_iff_slices isRegular_aleph_one
    (isRegular_succ aleph0_lt_aleph_one.le) (Order.lt_succ _)

/-- Under failure of CH the lexicographic construction already supplies
both Boolean colours on every uncountable set. -/
theorem omegaTwo_bool_of_not_ch (h : Cardinal.continuum.{0} ≠ ℵ₁) :
    ∃ c : PairColoring (Point (Order.succ (ℵ₁ : Cardinal.{0}))) Bool, AllColors c ℵ₁ := by
  have size : #(Point (Order.succ (ℵ₁ : Cardinal.{0}))) ≤ #(ℕ → Bool) := by
    simp only [Point,mk_ord_toType,mk_arrow,mk_bool,mk_nat,Cardinal.lift_id,two_power_aleph0]
    exact Order.succ_le_of_lt (lt_of_le_of_ne aleph_one_le_continuum h.symm)
  obtain ⟨e⟩ := size
  simpa only [mk_nat,succ_aleph0] using allColors_sierpinski mk_nat.ge e

end InfinitaryCombinatorics
