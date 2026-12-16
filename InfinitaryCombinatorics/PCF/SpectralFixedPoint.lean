import InfinitaryCombinatorics.PCF.SpectralIdeal

/-!
# Localization of a failure to an aleph fixed point

Unlike a bound on a specified list, the size estimate holds on *every*
positive support of a single ultrafilter. The bound is unconditional,
including for sparse index sets and repeated coordinates.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}}

theorem spectralIdeal_fixed (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {U : Ideal I} (hu : U.IsUltrafilterDual) (he : Ideal.Le (spectralIdeal hr hp) U)
    {μ : Cardinal.{u}} (hm : μ.IsSingular) (hb : U.Eventually (· ∈ {i | a i < μ}))
    (ht : ∀ ξ < μ, U.Eventually (· ∈ {i | ξ < a i})) :
    ℵ_ μ.ord = μ := by
  rcases (le_aleph_ord μ).eq_or_lt with h | h
  · exact h.symm
  obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr hm.aleph0_le
  have hi := lt_ord.mp (aleph_lt_aleph.mp (hα.trans_lt h))
  have hw : ℵ₀ ≤ α.card :=
    (Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr ((hα.symm ▸ hm : (ℵ_ α).IsSingular).isSuccLimit_of_aleph))).trans
      (Ordinal.cof_le_card _)
  obtain ⟨D,c,hd,hc,hg,_,hint,all⟩ :=
    full_aleph_interval hα hw
  have cp (i) : #D < c i := hd.trans_lt (hg i)
  let T := {i | α.card < a i ∧ a i < μ}
  have hs : ¬ U.Small (· ∈ T) :=
    fun hl => hu.not_small_and_compl_small (· ∈ T) ⟨hl,U.eventually_and (ht _ hi) hb⟩
  have many := spectralIdeal_many hr hp hu he ht hs
  have sub (ν) (hn : Possible (fun i : T => a i.val) ν) : Possible c ν := by
    apply possible_of_progressive hc cp _ (fun i => (mk_set_le T).trans_lt (hp i.val)) hn
    intro i
    obtain ⟨j,hj⟩ := all _ (hr i.val) i.property.1 i.property.2
    exact hj ▸ possible_coordinate c hc j
  have lo : lift.{u+1} μ ≤ #{ν // Possible c ν} :=
    many.trans (mk_le_of_injective (f := fun x : {ν // Possible (fun i : T => a i.val) ν} =>
      (⟨x.val,sub _ x.property⟩ : {ν // Possible c ν}))
      (fun _ _ e => Subtype.ext (congrArg (Subtype.val : {ν // Possible c ν} → _) e)))
  have hsucc := hm.isSuccLimit
  have lt := hsucc.succ_lt (hsucc.succ_lt (hsucc.succ_lt (hsucc.succ_lt (hd.trans_lt hi))))
  exact False.elim <| lo.not_gt ((hint.spectrum_size_lt hc cp).trans (lift_lt.mpr lt))

theorem fixed_point_of_no_spectralSystem (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hn : ¬ ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C) :
    ∃ (U : Ideal I) (μ τ : Cardinal.{u}), U.IsUltrafilterDual ∧
      HasTrueCofinality (frame a U) (length τ) ∧
      GammaRepresentable μ (Order.succ #I) ℵ₀ τ ∧ ℵ_ μ.ord = μ ∧
      U.Eventually (· ∈ {i | a i < μ}) ∧ (∀ ξ < μ, U.Eventually (· ∈ {i | ξ < a i})) ∧
      ∀ S : Set I, ¬ U.Small (· ∈ S) →
        ¬ HasSpectralSystem (fun i : S => a i.val) ∧
        lift.{u+1} μ ≤ #{ν // Possible (fun i : S => a i.val) ν} := by
  obtain ⟨U,hu,he⟩ := exists_ultrafilterDual_ideal_extending _
    ((spectralIdeal_proper_iff hr hp).mpr hn)
  obtain ⟨τ,hτ,hc⟩ := ultra_tcf_indexed hr hu
  obtain ⟨μ,hb,ht,hg⟩ := singular_cut_of_light_fibres hr hp hu hτ hc
    (spectralIdeal_light hr hp he)
  exact ⟨U,μ,τ,hu,hc,hg,spectralIdeal_fixed hr hp hu he hg.1 hb ht,hb,ht,
    fun S hs => ⟨fun h => hs (he (· ∈ S) h),spectralIdeal_many hr hp hu he ht hs⟩⟩

/-- No constraint on the size or progressivity of the full spectrum. -/
theorem spectral_of_no_fixed_limit (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : ∀ μ, FactorLimit a μ → ℵ_ μ.ord ≠ μ) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C := by
  by_contra hn
  obtain ⟨U,μ,τ,hu,_,hg,hf,hb,ht,_⟩ := fixed_point_of_no_spectralSystem hr hp hn
  apply h μ ⟨hg.1.pos,?_⟩ hf
  intro ξ hξ
  by_contra! he
  apply hu.isProper
  refine U.subset_small (U.eventually_and (ht _ hξ) hb) ?_
  intro i _ hi
  exact (he i hi.1).not_gt hi.2

end InfinitaryCombinatorics.PCF
