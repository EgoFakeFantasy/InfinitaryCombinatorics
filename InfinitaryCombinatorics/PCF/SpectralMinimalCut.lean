import InfinitaryCombinatorics.PCF.SpectralDiagonalLimit

/-!
# The first bad factor cut

Localize at the least strict upper bound of a failing subproduct. At
countable cofinality, even *below the cofinality of the particular
ultrafilter witnessing this failure*, the upper spectrum cannot be
countable. There is no hypothesis about pseudopowers at earlier cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ τ : Cardinal.{u}}

/-- One ultrafilter at the least failing cut, not just one with
cofinality approaching a fixed point. -/
theorem spectralIdeal_first_limit (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hn : ¬ HasSpectralSystem a) :
    ∃ (μ τ : Cardinal.{u}) (U : Ideal I), U.IsUltrafilterDual ∧
      Ideal.Le (spectralIdeal hr hp) U ∧
      HasTrueCofinality (frame a U) (length τ) ∧
      FactorLimit a μ ∧ GammaRepresentable μ (Order.succ #I) ℵ₀ τ ∧ ℵ_ μ.ord = μ ∧
      U.Eventually (· ∈ {i | a i < μ}) ∧
      ∀ ξ < μ, (spectralIdeal hr hp).Small (· ∈ {i | a i < ξ}) := by
  let J := spectralIdeal hr hp
  let D := {ξ | ¬ J.Small (· ∈ {i | a i < ξ})}
  obtain ⟨L,hL⟩ := Cardinal.bddAbove_of_small (s := range a)
  have ne : D.Nonempty := by
    refine ⟨Order.succ L,fun h => (spectralIdeal_proper_iff hr hp).mpr hn
      (J.subset_small h fun i _ => Order.lt_succ_iff.mpr (hL (mem_range_self i)))⟩
  obtain ⟨μ,hμ,hmin⟩ := Cardinal.lt_wf.has_min D ne
  have early (ξ) (hξ : ξ < μ) : J.Small (· ∈ {i | a i < ξ}) :=
    by_contra fun h => hmin ξ h hξ
  obtain ⟨U,hu,he,hb⟩ := (SetIdeal.positive_iff_ultra J {i | a i < μ}).mp hμ
  obtain ⟨τ,hτ,hc⟩ := ultra_tcf_indexed hr hu
  obtain ⟨χ,hχ,ht,hg⟩ := singular_cut_of_light_fibres hr hp hu hτ hc
    (spectralIdeal_light hr hp he)
  have e : χ = μ := by
    rcases lt_trichotomy χ μ with h|h|h
    · exact (hu.not_small_and_compl_small _ ⟨he _ (early _ h),hχ⟩).elim
    · exact h
    exact (hu.isProper.not_eventually_of_forall_not
      (fun i h' => (show μ < a i from h'.1).not_ge (show a i < μ from h'.2).le)
      (U.eventually_and (ht μ h) hb)).elim
  subst χ
  refine ⟨μ,τ,U,hu,he,hc,⟨hg.1.pos,?_⟩,hg,spectralIdeal_fixed hr hp hu he hg.1 hχ ht,hχ,early⟩
  intro ξ hξ
  by_contra! hn'
  exact hu.isProper.not_eventually_of_forall_not (fun i h => (hn' i h.1).not_gt h.2)
    (U.eventually_and (ht _ hξ) hχ)

/-- At a countable-cofinality singular cut, pass to the actual
generator of the witnessing product before counting the upper labels. -/
theorem spectralIdeal_many_above (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hm : μ.IsSingular) (hcf : μ.ord.cof = ℵ₀)
    {U : Ideal I} (hu : U.IsUltrafilterDual) (he : Ideal.Le (spectralIdeal hr hp) U)
    (hc : HasTrueCofinality (frame a U) (length τ))
    (hs : ∀ ξ < μ, (spectralIdeal hr hp).Small (· ∈ {i | a i < ξ})) {S : Set I} (hS : ¬ U.Small (· ∈ S)) :
    ¬ {ν | OnSupport a S ν ∧ μ ≤ ν ∧ ν ≤ τ}.Countable := by
  intro h
  obtain ⟨T,hT⟩ := progressive_generator hr hp (show Possible a τ from by
    obtain ⟨ν,hν,hc'⟩ := ultra_tcf_indexed hr hu
    obtain rfl := unique_tcf _ hc hc'
    exact ⟨hν,_,hu,hc⟩)
  let W := S ∩ T
  have hw : ¬ U.Small (· ∈ W) := by
    apply mt (hu.small_iff_not_eventually _).mp
    exact not_not.mpr (U.eventually_and ((hu.small_or_compl_small _).resolve_left hS)
      ((hu.small_or_compl_small _).resolve_left (ultra_generator hr hp hT hu hc)))
  apply hw
  apply he
  obtain ⟨A,b,hA,hb,_⟩ := singular_factors hm
  haveI : Countable A := mk_le_aleph0_iff.mp (hA.trans hcf).le
  haveI : Nonempty A := mk_ne_zero_iff.mp ((hA.trans hcf).trans_ne aleph0_ne_zero)
  obtain ⟨e,onto⟩ := exists_surjective_nat A
  apply HasSpectralSystem.of_countable_boundary (a := fun i : W => a i.val)
    (μ := μ) (fun i => hr i.val) (fun i => (mk_set_le W).trans_lt (hp i.val)) (b ∘ e)
  · intro ν hl
    obtain ⟨i,hi⟩ := hb.tend _ hl
    obtain ⟨n,rfl⟩ := onto i
    exact ⟨n,hi _ le_rfl⟩
  · intro n
    let B := {i : W | a i.val < b (e n)}
    have good : HasSpectralSystem (fun i : {i // a i < b (e n)} => a i.val) :=
      hs _ (hb.below _)
    exact good.comap (fun i => hr i.val) (fun i : B => ⟨i.val.val,i.property⟩)
      (fun i => ((mk_set_le B).trans (mk_set_le W)).trans_lt (hp i.val.val))
  apply h.mono
  rintro ν ⟨hν,hle⟩
  have hv := (possible_restrict_iff hr W).mp hν
  exact ⟨hv.mono inter_subset_left,hle,
    Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hT.small _ (hv.mono inter_subset_right))⟩

end InfinitaryCombinatorics.PCF
