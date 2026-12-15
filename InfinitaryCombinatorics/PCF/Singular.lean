import InfinitaryCombinatorics.PCF.Closure
import InfinitaryCombinatorics.PCF.DiagonalScale
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Singular arithmetic on indexed products. We build a progressive family
from a cofinal subset of the initial ordinal, without fixing its cofinality. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ θ : Cardinal.{u}}

/-- An internal-sized cofinal index set, with strictly larger regular labels. -/
theorem singular_factors (hk : κ.IsSingular) :
    ∃ (S : Set (Point κ)) (a : S → Cardinal.{u}), #S = κ.ord.cof ∧
      Factors a κ ∧ ∀ i, #S < a i := by
  obtain ⟨S, hs, he⟩ := Order.exists_cof_eq (Point κ)
  have hc : #S = κ.ord.cof := he.trans (Ordinal.cof_toType _)
  have hω : ℵ₀ < κ := hk.aleph0_le.lt_of_ne fun h =>
    hk.not_isRegular (h ▸ isRegular_aleph0)
  let o (i : S) := (Ordinal.ToType.mk.symm i.val).val
  let m (i : S) := max (max ℵ₀ #S) (o i).card
  let a (i : S) := Order.succ (m i)
  refine ⟨S, a, hc, ⟨fun i => isRegular_succ ((le_max_left _ _).trans (le_max_left _ _)),
    fun i => hk.isSuccLimit.succ_lt ?_, ?_⟩,
    fun i => lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (Order.lt_succ (m i))⟩
  · exact max_lt (max_lt hω (hc.trans_lt hk.cof_ord_lt))
      (lt_ord.mp (Ordinal.ToType.mk.symm i.val).property)
  · intro μ hμ
    let x : Point κ := Ordinal.ToType.mk ⟨μ.ord, ord_lt_ord.mpr hμ⟩
    obtain ⟨y, hy, hxy⟩ := hs x
    refine ⟨⟨y,hy⟩, fun j hj => ?_⟩
    have ho : μ.ord ≤ o j := by
      have h := Ordinal.ToType.mk.symm.monotone (hxy.trans (show y ≤ j.val from hj))
      simpa only [x, OrderIso.symm_apply_apply] using! h
    exact ((ord_le.mp ho).trans (le_max_right _ _)).trans_lt (Order.lt_succ (m j))

variable {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}}

theorem Factors.power_bound (ha : Factors a κ) : #(Section a) ≤ κ ^ #I := by
  calc
    #(Section a) = Cardinal.prod (fun i => #(Point (a i))) := mk_pi _
    _ ≤ Cardinal.prod (fun _ : I => κ) := Cardinal.prod_le_prod _ _ fun i =>
      (mk_ord_toType _).trans_le (ha.below i).le
    _ = κ ^ #I := prod_const' _ _

/-- Every proper ideal dual to a filter extending the tails sees cofinality above κ. -/
theorem Factors.tail_lower (ha : Factors a κ) (hi : #I < κ)
    {U : Ideal I} (hu : U.IsProper) (htail : ∀ i, U.Eventually (fun j => i ≤ j))
    (ht : HasTrueCofinality (frame a U) (length θ)) : κ < θ := by
  by_contra! h
  obtain ⟨s⟩ := ht.hasScaleWitness
  obtain ⟨g, hg⟩ := ha.directed hi ((mk_length_level θ).trans_le h) s.seq
  obtain ⟨α,hα⟩ := s.cofinal g
  obtain ⟨i, hi⟩ := hg α
  exact hu.not_eventually_of_forall_not (fun j hw => (hi j hw.1).not_ge hw.2)
    (U.eventually_and (htail i) hα)

theorem Factors.tail_tcf (ha : Factors a κ) (hi : #I < κ) :
    ∃ (μ : Cardinal.{u}) (U : Ideal I), μ.IsRegular ∧ U.IsUltrafilterDual ∧
      (∀ i, U.Eventually (fun j => i ≤ j)) ∧ HasTrueCofinality (frame a U) (length μ) := by
  obtain ⟨i, _⟩ := ha.tend _ hi
  letI : Nonempty I := ⟨i⟩
  let J := SetIdeal.ofFilter (Filter.atTop : Filter I)
  have hj : J.IsProper := by
    unfold J
    rw [← SetIdeal.dual_neBot_iff, SetIdeal.dual_ofFilter]
    infer_instance
  obtain ⟨U, hu, hle⟩ := exists_ultrafilterDual_ideal_extending J hj
  obtain ⟨μ, hm, ht⟩ := ultra_tcf_indexed ha.regular hu
  refine ⟨μ,U,hm,hu,fun j => hle _ ?_,ht⟩
  exact Filter.mem_of_superset (Filter.mem_atTop j) fun _ h => not_not.mpr h

theorem Factors.possible_above (ha : Factors a κ) (hi : #I < κ) :
    ∃ μ, Possible a μ ∧ κ < μ := by
  obtain ⟨μ,U,hm,hu,hU,ht⟩ := ha.tail_tcf hi
  exact ⟨μ,⟨hm,U,hu,ht⟩,ha.tail_lower hi hu.isProper hU ht⟩

theorem Factors.strong_limit_power (ha : Factors a κ) (hi : #I < κ) (hk : κ.IsStrongLimit) :
    κ ^ #I = 2 ^ κ := by
  have hn := (aleph0_pos.trans_le (ha.large_index hk.aleph0_le)).ne'
  have hl : κ ≤ Cardinal.sum a := by
    by_contra! h
    obtain ⟨i, hi⟩ := ha.tend _ h
    exact (hi i le_rfl).not_ge (le_sum a i)
  apply le_antisymm
  · calc
      κ ^ #I ≤ (2 ^ κ) ^ #I := power_le_power_right (cantor _).le
      _ = 2 ^ κ := by rw [← power_mul, mul_eq_left hk.aleph0_le hi.le hn]
  · calc
      2 ^ κ ≤ 2 ^ Cardinal.sum a := power_le_power_left (by simp) hl
      _ = Cardinal.prod (fun i => 2 ^ a i) := power_sum _ _
      _ ≤ Cardinal.prod (fun _ : I => κ) := Cardinal.prod_le_prod _ _ fun i =>
        (hk.isStrongPrelimit (ha.below i)).le
      _ = κ ^ #I := prod_const' _ _

theorem singular_strong_limit_power (hk : κ.IsSingular) (hl : κ.IsStrongLimit) :
    κ ^ κ.ord.cof = 2 ^ κ := by
  obtain ⟨S, a, he, ha, _⟩ := singular_factors hk
  exact he ▸ ha.strong_limit_power (he.trans_lt hk.cof_ord_lt) hl

/-- The maximum of the constructed spectrum lies in the singular
arithmetic interval, and the top reduced product realizes it. -/
theorem singular_spectrum (hk : κ.IsSingular) :
    ∃ (S : Set (Point κ)) (a : S → Cardinal.{u}) (μ : Cardinal.{u}),
      #S = κ.ord.cof ∧ Factors a κ ∧ (∀ i, #S < a i) ∧
      Order.succ κ ≤ μ ∧ μ ≤ κ ^ κ.ord.cof ∧ Possible a μ ∧
      (∀ θ, Possible a θ → θ ≤ μ) ∧
      HasTrueCofinality (frame a (belowIdeal a μ)) (length μ) := by
  obtain ⟨S, a, he, ha, hp⟩ := singular_factors hk
  have hi := he.trans_lt hk.cof_ord_lt
  obtain ⟨i, _⟩ := ha.tend _ hi
  letI : Nonempty S := ⟨i⟩
  obtain ⟨ν, hv, hl⟩ := ha.possible_above hi
  obtain ⟨μ, hm, hm', ht⟩ := progressive_fundamental ha.regular hp
  exact ⟨S, a, μ, he, ha, hp, Order.succ_le_of_lt (hl.trans_le (hm' ν hv)),
    hm.upper.trans (ha.power_bound.trans_eq (congrArg (κ ^ ·) he)), hm, hm', ht⟩

end InfinitaryCombinatorics.PCF
