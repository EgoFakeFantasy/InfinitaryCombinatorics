import InfinitaryCombinatorics.PCF.SpectralLoadCriterion
import InfinitaryCombinatorics.PCF.SpectralFixedPoint
import InfinitaryCombinatorics.PCF.PpWidthStability

/-!
# A large cohort at a single aleph fixed point

The width bound is for actual first occurrences, not for a larger
ambient class of representable cardinals. It holds without a
cofinality restriction on the cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ ν : Cardinal.{u}}

theorem FirstTrace.representation (h : FirstTrace a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : FactorLimit a μ) : GammaRepresentable μ (Order.succ #I) ℵ₀ ν := by
  obtain ⟨U,hu,pos,ht⟩ := h.2.1
  let T := {i | a i < μ}
  have he : U.Eventually (· ∈ T) := (hu.small_or_compl_small (· ∈ T)).resolve_left pos
  obtain ⟨hk,hc⟩ := restrict_tcf hr hu.isProper (h.possible hr).1 ht he
  refine GammaRepresentable.of_product (hl.singular hr hp)
    (Order.succ_le_iff.mpr (hl.size hp).2) (Order.lt_succ_iff.mpr (mk_set_le T))
    (fun i : T => hr i.val) (fun i => i.property) hk (complete_aleph0 _)
    ?_ (h.possible hr).1 hc
  intro θ hθ
  have sm : U.Small (· ∈ {i | a i ≤ θ}) := by_contra fun hn => h.2.2 θ hθ ⟨U,hu,hn,ht⟩
  apply U.subset_small sm
  rintro _ ⟨i,rfl,hi⟩
  exact le_of_not_gt hi

/-- A large first cohort is possible only at an aleph fixed point. -/
theorem first_trace_fixed (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : FactorLimit a μ) (big : lift.{u+1} μ ≤ #{ν // FirstTrace a μ ν}) :
    ℵ_ μ.ord = μ := by
  have hm := hl.singular hr hp
  rcases (le_aleph_ord μ).eq_or_lt with h | h
  · exact h.symm
  obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr hm.aleph0_le
  have hi := lt_ord.mp (aleph_lt_aleph.mp (hα.trans_lt h))
  have hw : ℵ₀ ≤ α.card :=
    (Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr ((hα.symm ▸ hm : (ℵ_ α).IsSingular).isSuccLimit_of_aleph))).trans
      (Ordinal.cof_le_card _)
  obtain ⟨D,c,hd,hc,hg,_,hint,all⟩ := full_aleph_interval hα hw
  have cp (i) := hd.trans_lt (hg i)
  let T := {i | α.card < a i ∧ a i < μ}
  have sub (ν) (hn : FirstTrace a μ ν) : Possible c ν := by
    obtain ⟨U,hu,pos,ht⟩ := hn.2.1
    have sm : U.Small (· ∈ {i | a i ≤ α.card}) := by_contra fun h =>
      hn.2.2 _ hi ⟨U,hu,h,ht⟩
    have ev : U.Eventually (· ∈ T) := U.eventually_and
      (U.subset_small sm (fun _ h => le_of_not_gt h)) ((hu.small_or_compl_small _).resolve_left pos)
    have hν := (hn.possible hr).1
    obtain ⟨_,hk'⟩ := restrict_tcf hr hu.isProper hν ht ev
    have hv := hu.restrictAlong (Subtype.val : T → I) Subtype.val_injective
      (U.eventually_mono ev fun i h => ⟨⟨i,h⟩,rfl⟩)
    have hs : Possible (fun i : T => a i.val) ν :=
      ⟨hν,_,hv,hk'⟩
    apply possible_of_progressive hc cp _ (fun i => (mk_set_le T).trans_lt (hp i.val)) hs
    intro i
    obtain ⟨j,hj⟩ := all _ (hr i.val) i.property.1 i.property.2
    exact hj ▸ possible_coordinate c hc j
  have lo : lift.{u+1} μ ≤ #{ν // Possible c ν} :=
    big.trans (mk_le_of_injective (f := fun x : {ν // FirstTrace a μ ν} =>
      (⟨x.val,sub _ x.property⟩ : {ν // Possible c ν}))
      (fun _ _ e => Subtype.ext (congrArg (Subtype.val : {ν // Possible c ν} → _) e)))
  have hs := hm.isSuccLimit
  have lt := hs.succ_lt (hs.succ_lt (hs.succ_lt (hs.succ_lt (hd.trans_lt hi))))
  exact False.elim <| lo.not_gt ((hint.spectrum_size_lt hc cp).trans (lift_lt.mpr lt))

/-- A failure entails strictly more than μ distinct new labels. -/
theorem spectral_trace_jump (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (bad : ¬ HasSpectralSystem a) :
    ∃ μ, FactorLimit a μ ∧ μ.IsSingular ∧ ℵ_ μ.ord = μ ∧
      lift.{u+1} μ < #{ν // FirstTrace a μ ν} ∧
      ℵ_ (μ.ord + (Order.succ μ).ord) ≤ ppGammaStrict μ (Order.succ #I) ℵ₀ := by
  classical
  have hn : ¬ ∀ μ, FactorLimit a μ → ∃ f : Point μ → Cardinal.{u},
      ∀ ν, FirstTrace a μ ν → ν ∈ range f := fun h => bad (spectral_of_first_lists hr hp h)
  push Not at hn
  obtain ⟨μ,hl,loss⟩ := hn
  have big : lift.{u+1} μ < #{ν // FirstTrace a μ ν} := by
    by_contra! le
    obtain ⟨e⟩ : Nonempty ({ν // FirstTrace a μ ν} ↪ Point μ) := by
      rw [← lift_mk_le',show #(Point μ) = μ from mk_ord_toType _,lift_id'.{u,u+1}]
      exact le
    let f (i : Point μ) := if h : ∃ x, e x = i then h.choose.val else 0
    obtain ⟨ν,hν,miss⟩ := loss f
    have h₀ : ∃ t, e t = e ⟨ν,hν⟩ := ⟨_,rfl⟩
    refine miss ⟨e ⟨ν,hν⟩,?_⟩
    have he₀ : f (e ⟨ν,hν⟩) = h₀.choose.val := dif_pos h₀
    rw [he₀,e.injective h₀.choose_spec]
  have hs := hl.singular hr hp
  have hf := first_trace_fixed hr hp hl big.le
  refine ⟨μ,hl,hs,hf,big,?_⟩
  by_contra! short
  have low := hf.le.trans ((Order.le_succ _).trans
    (ppGammaStrict_lower hs (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le
      (Order.lt_succ_iff.mpr hl.cof_le)))
  obtain ⟨f,hit⟩ := interval_list_of_short_jump hs.aleph0_le low short
  obtain ⟨ν,hν,miss⟩ := loss f
  exact miss (hit _ (hf.le.trans hν.1.le) (hν.representation hr hp hl).le_pp)

end InfinitaryCombinatorics.PCF
