import InfinitaryCombinatorics.PCF.AlephIndex
import InfinitaryCombinatorics.PCF.AdaptiveHulls

/-!
# Sharp index bounds for powers below the index

Abraham–Magidor, *Cardinal Arithmetic*, Corollary 5.15 and
Exercise 5.17(1). First compute the single-block cover as a
supremum of pseudopowers with a fixed support bound. It need
not be a maximum. Then count an interval of regulars by jumps
and recover the cardinal power using the sizes of the blocks.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {a : I → Cardinal.{u}} {α : Ordinal.{u}}
  {κ θ μ ν τ M : Cardinal.{u}}

/-- A supremum, with the ambient cardinal included to handle the
case that no singular base in the interval has small cofinality. -/
theorem small_support_pp_lub (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ) (hx : Order.succ κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    IsLUB (insert #X {τ | ∃ ν, ν.IsSingular ∧ κ < ν ∧ ν ≤ #X ∧ ν.ord.cof ≤ θ ∧
      ppAt ν θ = τ}) (covSize X κ θ 2) := by
  have hc : CoverBound X κ θ 2 (covSize X κ θ 2) := (covSize_spec hk one_lt_two).1
  constructor
  · rintro τ (rfl | ⟨ν,hν,hl,hu,_,rfl⟩)
    · exact hc.base (ht.trans hk) ((Order.lt_succ _).trans hx) (one_lt_aleph0.le.trans ht)
    exact hc.ppAt_le hν hk hl hu
  intro M hM
  have hm : #X ≤ M := hM (mem_insert _ _)
  apply (small_support_cover ht hk hx hr hi ha hb hall).2
  rintro τ ⟨S,hS,hw⟩
  have hr' (i : S) := hr i.val
  have hp' (i : S) := hS.trans_lt (hk.trans_lt (ha i.val))
  have h := (possible_restrict_iff hr S).mpr hw
  rcases ((completePossible_aleph0_iff hr').mpr h).coordinate_or_limit hr' hp' with
    ⟨i,rfl⟩ | ⟨ν,hν,hw'⟩
  · exact (hb i.val).trans hm
  obtain ⟨i,_,hl⟩ := hν.2 _ hν.1
  have hv := hν.singular hr' hp'
  have hl' := (ha i.val).trans hl
  have hu : ν ≤ #X := by
    by_contra! h'
    obtain ⟨j,hj,_⟩ := hν.2 _ h'
    exact hj.not_ge (hb j.val)
  have ht' := (hw'.mono (Order.succ_le_succ hS) le_rfl).le_pp
  rw [ppGammaStrict_aleph0 hv (hk.trans_lt hl')] at ht'
  exact ht'.trans (hM (.inr ⟨ν,hv,hl',hu,hν.cof_le.trans hS,rfl⟩))

/-- Every regular strictly between the ambient size and the cover
has an actual representation, possibly at a smaller base. -/
theorem small_support_interval (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ) (hx : Order.succ κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a)
    (hτ : τ.IsRegular) (hl : #X < τ) (hu : τ < covSize X κ θ 2) :
    ∃ ν, ν.IsSingular ∧ κ < ν ∧ ν ≤ #X ∧ Represented ν θ τ := by
  by_contra hn
  apply hu.not_ge
  apply (small_support_pp_lub ht hk hx hr hi ha hb hall).2
  rintro ρ (rfl | ⟨ν,hν,hv,he,_,rfl⟩)
  · exact hl.le
  by_contra! h'
  rw [← ppGammaStrict_aleph0 hν (hk.trans_lt hv)] at h'
  exact hn ⟨ν,hν,hv,he,(GammaRepresentable.of_lt_pp hτ (he.trans_lt hl) h').represented⟩

/-- Count functions by covering their ranges, not by bounding the size
of all subsets of the blocks. -/
theorem power_eq_cover (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ) (hx : κ < #X) :
    #X ^ θ = max (covSize X κ θ 2) (κ ^ θ) := by
  classical
  have ho := one_lt_aleph0.le.trans ht
  letI : Nonempty (Point θ) := mk_ne_zero_iff.mp
    ((aleph0_pos.trans_le ht).trans_eq (mk_ord_toType _).symm).ne'
  apply le_antisymm
  · let N := max (covSize X κ θ 2) (κ ^ θ)
    have hn : ℵ₀ ≤ N := (ht.trans hk).trans ((self_le_power _ ho).trans (le_max_right _ _))
    obtain ⟨P,hP,hb,h⟩ := (covSize_spec (X := X) hk one_lt_two).1
    let F (C : P) := range (fun g : Point θ → C.val => fun i => (g i).val)
    have he : (⋃ C, F C) = Set.univ := by
      apply eq_univ_of_forall
      intro g
      obtain ⟨C,hC,hc⟩ := single_block (range_nonempty g)
        (h _ (mk_range_le.trans_eq (mk_ord_toType _)))
      exact mem_iUnion.mpr ⟨⟨C,hC⟩,fun i => ⟨g i,hc (mem_range_self i)⟩,rfl⟩
    have hf (C : P) : #(F C) ≤ N := by
      refine mk_range_le.trans ?_
      rw [mk_arrow,lift_id,lift_id,Point,mk_ord_toType]
      exact (power_le_power_right (hb _ C.property)).trans (le_max_right _ _)
    have hN := union_size hn (hP.trans (le_max_left _ _)) hf
    rwa [he,mk_univ,mk_arrow,lift_id,lift_id,Point,mk_ord_toType] at hN
  refine max_le ((covSize_spec hk one_lt_two).2 ?_) (power_le_power_right hx.le)
  obtain ⟨P,hP,hb,h⟩ := (show CoverBound X θ θ 2 (Order.cof (FixedSets X θ)) by
    rw [fixedSets_cof ht (hk.trans hx.le)]
    exact (covSize_spec le_rfl one_lt_two).1)
  refine ⟨P,hP.trans ?_,fun C hC => (hb C hC).trans hk,h⟩
  rw [power_eq_cof_max ht (hk.trans_lt hx)]
  exact le_max_left _ _

/-- A common bound for every infinite exponent up to the block size,
including θ = cf α and θ = ℵ₀. -/
theorem aleph_cover_index (hm : (#X).IsSingular) (he : ℵ_ α = #X)
    (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ) (hx : κ < #X) (hα : α.card ≤ κ) :
    covSize X κ θ 2 < ℵ_ (Order.succ (κ ^ θ)).ord ∧
      #X ^ θ < ℵ_ (Order.succ (κ ^ θ)).ord := by
  obtain ⟨_,_,hi,hr,ha,hb,hall⟩ := aleph_interval hm he (ht.trans hk) hα
  have h₂ : 2 ≤ κ := (two_le_iff_one_lt.mpr one_lt_aleph0).trans (ht.trans hk)
  have hc : covSize X κ θ 2 < ℵ_ (Order.succ (κ ^ θ)).ord := by
    refine lt_of_lt_of_le (represented_index_bound (α := α) ht ?_)
      (aleph_le_aleph.mpr (ord_le_ord.mpr (Order.succ_le_succ
        (power_le_power_right (max_le h₂ hα)))))
    intro ρ hr' hl hu
    obtain ⟨ν,hν,hk',hle,hw⟩ := small_support_interval ht hk (hm.isSuccLimit.succ_lt hx)
      hr hi ha (fun i => (hb i).le) hall hr' (he.symm.trans_lt hl) hu
    exact ⟨ν,hν,hk.trans_lt hk',hle.trans_eq he.symm,hw⟩
  refine ⟨hc,?_⟩
  rw [power_eq_cover ht hk hx]
  exact max_lt hc ((Order.lt_succ _).trans_le (le_aleph_ord _))

/-- The regulars at and below a limit index control the small exponents;
there is no strong limit assumption on the aleph. -/
theorem aleph_power_index (hs : Order.IsSuccLimit α) (hα : α.card < ℵ_ α)
    (ht : ℵ₀ ≤ θ) (hk : θ ≤ α.card) :
    covSize (Point (ℵ_ α)) α.card θ 2 < ℵ_ (Order.succ (α.card ^ θ)).ord ∧
      (ℵ_ α) ^ θ < ℵ_ (Order.succ (α.card ^ θ)).ord := by
  have he := (mk_ord_toType (ℵ_ α)).symm
  have hm : (ℵ_ α).IsSingular := isSingular_aleph_iff.mpr
    ⟨hs,(Ordinal.cof_le_card _).trans_lt hα⟩
  have h := aleph_cover_index (he ▸ hm) he ht hk (hα.trans_eq he) le_rfl
  exact ⟨h.1,by rw [he]; exact h.2⟩

/-- Abraham–Magidor, Corollary 5.15. -/
theorem aleph_cof_index (hs : Order.IsSuccLimit α) (hα : α.card < ℵ_ α) :
    covSize (Point (ℵ_ α)) α.card α.cof 2 < ℵ_ (Order.succ (α.card ^ α.cof)).ord ∧
      (ℵ_ α) ^ α.cof < ℵ_ (Order.succ (α.card ^ α.cof)).ord :=
  aleph_power_index hs hα (Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr hs)) (Ordinal.cof_le_card _)

/-- Abraham–Magidor, Exercise 5.17(1), countable powers. -/
theorem aleph_countable_index (hs : Order.IsSuccLimit α) (hα : α.card < ℵ_ α) :
    (ℵ_ α) ^ ℵ₀ < ℵ_ (Order.succ (α.card ^ ℵ₀)).ord :=
  (aleph_power_index hs hα le_rfl ((Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr hs)).trans (Ordinal.cof_le_card _))).2

end InfinitaryCombinatorics.PCF
