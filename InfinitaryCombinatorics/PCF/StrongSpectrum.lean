import InfinitaryCombinatorics.PCF.SingularArithmetic
import InfinitaryCombinatorics.PCF.SingularScales

/-!
# Actual spectra under Shelah's Strong Hypothesis

A noncoordinate possible cofinality must come from a singular
accumulation point of the factors. Under SSH this is an exact
description, also for complete ideals. At each such limit, the
product over the given factors below the limit already has true
cofinality the successor modulo bounded labels.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ σ τ : Cardinal.{u}} {J : Ideal I}

/-- Strict accumulation from below. Positivity rules out zero. -/
def FactorLimit (a : I → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  0 < μ ∧ ∀ ξ < μ, ∃ i, ξ < a i ∧ a i < μ

theorem FactorLimit.cof_le (h : FactorLimit a μ) : μ.ord.cof ≤ #I := by
  by_contra! hn
  let T := {i | a i < μ}
  let b (i : T) := a i.val
  have hb : (⨆ i, b i) < μ := iSup_lt_of_lt_cof_ord ((mk_set_le T).trans_lt hn)
    (fun i => i.property)
  obtain ⟨j,hj,hl⟩ := h.2 _ hb
  exact hj.not_ge (le_ciSup (Cardinal.bddAbove_of_small (s := range b)) ⟨j,hl⟩)

theorem FactorLimit.size (h : FactorLimit a μ) (hp : ∀ i, #I < a i) :
    μ.ord.cof ≤ #I ∧ #I < μ := by
  obtain ⟨i,_,hi⟩ := h.2 0 h.1
  exact ⟨h.cof_le,(hp i).trans hi⟩

theorem FactorLimit.singular (h : FactorLimit a μ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) : μ.IsSingular := by
  obtain ⟨i,_,hi⟩ := h.2 0 h.1
  exact ⟨(hr i).aleph0_le.trans hi.le,((h.size hp).1.trans_lt (h.size hp).2).ne⟩

/-- Use the least initial segment positive for the original ideal.
A positive last fibre gives a coordinate, even with repetitions.
Otherwise the strict initial segment itself gives a representation. -/
theorem CompletePossible.coordinate_or_limit (h : CompletePossible a σ τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ GammaRepresentable μ (Order.succ #I) σ τ := by
  obtain ⟨ht,J,hj,hσ,htcf⟩ := h
  obtain ⟨s⟩ := strict_scale_of_tcf hr htcf ht
  let D := {ν : Cardinal.{u} | ¬ J.Small (fun i => a i ≤ ν)}
  obtain ⟨L,hL⟩ := Cardinal.bddAbove_of_small (s := range a)
  have hb : L ∈ D := fun h => hj (J.subset_small h fun i _ => hL (mem_range_self i))
  obtain ⟨μ,hn,hmin⟩ := Cardinal.lt_wf.has_min D ⟨L,hb⟩
  have on_pos (S : Set I) (hp : ¬ J.Small (· ∈ S)) :
      (J.restrictAlong (Subtype.val : S → I)).IsProper ∧
      HasTrueCofinality (frame (fun i : S => a i.val)
        (J.restrictAlong (Subtype.val : S → I))) (length τ) := by
    have hk : (J.restrictAlong (Subtype.val : S → I)).IsProper := fun h =>
      hp (J.subset_small h fun i hi => ⟨⟨i,hi⟩,rfl,trivial⟩)
    obtain ⟨t⟩ := strict_restrict hr s S
    exact ⟨hk,tcf_of_scale _ ht (t.toScale hk)⟩
  let F := {i | a i = μ}
  by_cases hf : J.Small (· ∈ F)
  · right
    let T := {i | a i < μ}
    have ht' : ¬ J.Small (· ∈ T) := by
      intro hx
      exact hn (J.subset_small (J.union_small hx hf) fun i hi =>
        lt_or_eq_of_le (show a i ≤ μ from hi))
    have hb' (ξ) (hξ : ξ < μ) : J.Small (fun i => a i ≤ ξ) :=
      Classical.byContradiction fun h => hmin ξ h hξ
    have hl : FactorLimit a μ := by
      constructor
      · by_contra! hn'
        exact ht' (J.subset_small J.empty_small fun i hi =>
          (hn'.trans zero_le).not_gt (show a i < μ from hi))
      intro ξ hξ
      by_contra! h
      exact ht' (J.subset_small (hb' ξ hξ) fun i hi => le_of_not_gt fun hlt => (h i hlt).not_gt hi)
    obtain ⟨hk,hc⟩ := on_pos T ht'
    refine ⟨μ,hl,GammaRepresentable.of_product (hl.singular hr hp)
      (Order.succ_le_iff.mpr (hl.size hp).2) (Order.lt_succ_iff.mpr (mk_set_le T))
      (fun i : T => hr i.val) (fun i => i.property) hk (complete_restrict hσ T) ?_ ht hc⟩
    intro ξ hξ
    apply J.subset_small (hb' ξ hξ)
    rintro _ ⟨i,rfl,hi⟩
    exact le_of_not_gt hi
  left
  have hn' : F.Nonempty := by
    by_contra e
    exact hf (J.subset_small J.empty_small fun i h => e ⟨i,h⟩)
  obtain ⟨i,hi⟩ := hn'
  obtain ⟨hk,hc⟩ := on_pos F hf
  have he : (fun x : F => a x.val) = fun _ => a i :=
    funext fun x => (show a x.val = μ from x.property).trans (Eq.symm hi)
  rw [he] at hc
  exact ⟨i,(unique_tcf _ hc (constant_tcf (hr i) ((mk_set_le F).trans_lt (hp i)) hk)).symm⟩

/-- Tail comparison needs directedness only; the index type can
be as large as the limit, or larger. -/
theorem strict_directed_of_tails (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (he : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    (frame a J).PointwiseStrictDirectedBelow (Order.succ μ) := by
  apply pointwiseStrictDirectedBelow_succ_of_isSingular hm
  intro X hx g
  change X → Section a at g
  have coord (i) : ∃ b : Point (a i), #X < a i → ∀ x, g x i < b := by
    by_cases h : #X < a i
    · obtain ⟨b,hb⟩ := strict_bound (hr i) h (fun x => g x i)
      exact ⟨b,fun _ => hb⟩
    exact ⟨Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩,fun hn => (h hn).elim⟩
  choose b hb using coord
  exact ⟨b,fun x => J.eventually_mono (he _ hx) fun i h =>
    ⟨(hb i h x).le,(hb i h x).not_ge⟩⟩

/-- The given ideal contains the threshold ideal at μ⁺ whenever it
eventually sees factors above each ξ < μ. No SSH here. -/
theorem below_le_of_tails (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (he : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    (belowIdeal a (Order.succ μ)).Le J :=
  below_le_of_directed (strict_directed_of_tails hm hr he)

/-- Restricting to a large domain reflects true cofinality as well as
preserving it. The original ideal is recovered by pushforward. -/
theorem tcf_iff_restrict (hr : ∀ i, (a i).IsRegular) (hj : J.IsProper)
    (ht : τ.IsRegular) {S : Set I} (he : J.Eventually (· ∈ S)) :
    HasTrueCofinality (frame a J) (length τ) ↔
      HasTrueCofinality (frame (fun i : S => a i.val)
        (J.restrictAlong (Subtype.val : S → I))) (length τ) := by
  let p := (Subtype.val : S → I)
  let K := J.restrictAlong p
  have eq : K.pushforward p = J := by
    apply Ideal.ext
    intro T
    refine ⟨fun h => J.subset_small (J.union_small h he) ?_,fun h => J.subset_small h ?_⟩
    · intro i hi
      exact or_iff_not_imp_right.mpr fun hs => ⟨⟨i,not_not.mp hs⟩,rfl,hi⟩
    rintro _ ⟨i,rfl,hi⟩
    exact hi
  have hk : K.IsProper := by
    intro hn
    apply hj
    rw [← eq]
    exact hn
  refine ⟨fun h => (restrict_tcf hr hj ht h he).2, fun h => ?_⟩
  have hf (i : I) : #{j // p j = i} < a i := by
    haveI : Subsingleton {j // p j = i} := ⟨fun x y =>
      Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
    exact (mk_lt_aleph0_iff.mpr inferInstance).trans_le (hr i).aleph0_le
  rw [← eq]
  exact tcf_pushforward_of_small_fibres p (fun _ => rfl) hr hf hk ht h

namespace ShelahStrong
variable (h : ShelahStrong.{u})
include h

theorem possible_le_succ (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : ∀ i, a i ≤ μ) (hw : Possible a τ) : τ ≤ Order.succ μ := by
  rcases ((completePossible_aleph0_iff hr).mpr hw).coordinate_or_limit hr hp with
    ⟨i,rfl⟩ | ⟨ν,hν,hv⟩
  · exact (hu i).trans (Order.le_succ _)
  have hl : ν ≤ μ := by
    by_contra! hf
    obtain ⟨i,hi,_⟩ := hν.2 _ hf
    exact hi.not_ge (hu i)
  rw [((h.gamma_iff (hν.singular hr hp) (Order.succ_le_iff.mpr (hν.size hp).2)
    le_rfl).mp hv).2.2]
  exact Order.succ_le_succ hl

/-- No thinning, no change of the given ideal, and no linear order on I. -/
theorem progressive_tcf_of_tails (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hu : ∀ i, a i < μ) (hj : J.IsProper)
    (he : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    HasTrueCofinality (frame a J) (length (Order.succ μ)) := by
  have ht := isRegular_succ hm.aleph0_le
  have hb : (belowIdeal a (Order.succ (Order.succ μ))).Small (· ∈ Set.univ) := by
    intro U hU _
    obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr hU
    exact (cofBelow_iff a hc _).mpr (Order.lt_succ_iff.mpr
      (h.possible_le_succ hr hp (fun i => (hu i).le) ⟨hν,U,hU,hc⟩))
  obtain ⟨s⟩ := (carries_iff hr hp ht univ).mpr hb
  exact tcf_of_scale _ ht ((s.withLargerIdeal _
    (localize_le (below_le_of_tails hm hr he)
      (J.eventually_of_forall fun _ => trivial))).toScale hj)

/-- The actual tail assertion needs only |I| < μ. Low coordinates can
be put back after constructing the scale on a large progressive set. -/
theorem tcf_of_tails (hm : μ.IsSingular) (hi : #I < μ) (hr : ∀ i, (a i).IsRegular)
    (hu : ∀ i, a i < μ) (hj : J.IsProper) (he : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    HasTrueCofinality (frame a J) (length (Order.succ μ)) := by
  let S := {i | #I < a i}
  have hs : J.Eventually (· ∈ S) := he _ hi
  have hk : (J.restrictAlong (Subtype.val : S → I)).IsProper := by
    intro hn
    exact hj (J.subset_small (J.union_small hn hs) fun i _ =>
      or_iff_not_imp_right.mpr fun hx => ⟨⟨i,not_not.mp hx⟩,rfl,trivial⟩)
  apply (tcf_iff_restrict hr hj (isRegular_succ hm.aleph0_le) hs).mpr
  refine h.progressive_tcf_of_tails hm (fun i => hr i.val)
    (fun i => (mk_set_le S).trans_lt i.property) (fun i => hu i.val) hk ?_
  intro ξ hξ
  apply J.subset_small (he ξ hξ)
  rintro _ ⟨i,rfl,hi⟩
  exact hi

theorem complete_possible_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : ℵ₀ ≤ σ) :
    CompletePossible a σ τ ↔ τ ∈ range a ∨
      ∃ μ, FactorLimit a μ ∧ σ ≤ μ.ord.cof ∧ τ = Order.succ μ := by
  constructor
  · intro hw
    rcases hw.coordinate_or_limit hr hp with ht | ⟨μ,hl,hg⟩
    · exact Or.inl ht
    exact Or.inr ⟨μ,hl,hg.cof_bounds.1,
      ((h.gamma_iff (hl.singular hr hp) (Order.succ_le_iff.mpr (hl.size hp).2)
        hs).mp hg).2.2⟩
  rintro (⟨i,rfl⟩ | ⟨μ,hl,hσ,rfl⟩)
  · exact (CompleteOn.coordinate (σ := σ) hr (show i ∈ (Set.univ : Set I) from trivial)).completePossible
  let T := {i | a i < μ}
  let c (i : T) := a i.val
  let K := boundedTags c hl.1
  have hk : K.IsProper := by
    rintro ⟨ξ,hξ,hb⟩
    obtain ⟨i,hi,hμ⟩ := hl.2 _ hξ
    exact hi.not_ge (hb ⟨i,hμ⟩ trivial)
  have hm := hl.singular hr hp
  have ht := h.progressive_tcf_of_tails hm (fun i : T => hr i.val)
    (fun i => (mk_set_le T).trans_lt (hp i.val)) (fun i => i.property) hk
    (fun ξ hξ => ⟨ξ,hξ,fun _ hi => le_of_not_gt hi⟩)
  exact ((completePossible_restrict_iff hr T).mp
    (show CompletePossible c σ (Order.succ μ) from
      ⟨isRegular_succ hm.aleph0_le,K,hk,boundedTags_complete hl.1 hσ,ht⟩)).completePossible

theorem possible_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    Possible a τ ↔ τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ τ = Order.succ μ := by
  rw [← completePossible_aleph0_iff hr,h.complete_possible_iff hr hp le_rfl]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨μ,hl,_,rfl⟩
    exact ⟨μ,hl,rfl⟩
  rintro ⟨μ,hl,rfl⟩
  exact ⟨μ,hl,(isRegular_cof (isSuccLimit_ord (hl.singular hr hp).aleph0_le)).aleph0_le,rfl⟩

theorem threshold_eq_bounded (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) :
    belowIdeal a (Order.succ μ) = boundedTags a hm.pos := by
  apply Ideal.ext
  intro S
  refine ⟨below_le_of_tails hm hr
    (J := boundedTags a hm.pos) (fun ξ hξ => ⟨ξ,hξ,fun _ hi => le_of_not_gt hi⟩) S,?_⟩
  rintro ⟨ξ,hξ,he⟩ U hU hn
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr hU
  apply (cofBelow_iff a hc _).mpr
  have hw := (possible_restrict_iff hr {i | S i}).mpr
    (show OnSupport a {i | S i} ν from ⟨U,hU,hn,hc⟩)
  exact (h.possible_le_succ (fun i : {i | S i} => hr i.val)
    (fun i => (mk_subtype_le _).trans_lt (hp _)) (fun i => he _ i.property) hw).trans_lt
    ((hm.isSuccLimit.succ_lt hξ).trans (Order.lt_succ μ))

theorem scale [LinearOrder I] (ha : Factors a μ) (hi : #I < μ) :
    Nonempty (TailScale a (Point (Order.succ μ))) := by
  obtain ⟨i,_⟩ := ha.tend _ hi
  letI : Nonempty I := ⟨i⟩
  have hl : FactorLimit a μ := by
    refine ⟨zero_le.trans_lt hi,fun ξ hξ => ?_⟩
    obtain ⟨j,hj⟩ := ha.tend _ hξ
    exact ⟨j,hj _ le_rfl,ha.below j⟩
  have hm : μ.IsSingular :=
    ⟨(ha.regular i).aleph0_le.trans (ha.below i).le,(hl.cof_le.trans_lt hi).ne⟩
  apply (tailScale_iff_tcf ha.regular (isRegular_succ hm.aleph0_le)).mpr
  apply h.tcf_of_tails hm hi ha.regular ha.below
  · rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  exact fun ξ hξ => tail_eventually_iff.mpr (ha.tend ξ hξ)

end ShelahStrong

/-- Conversely the given-products assertion already implies SSH.
The original ideal in each ordinary witness sees every tail. -/
theorem shelahStrong_iff_all_tails :
    ShelahStrong.{u} ↔ ∀ (μ : Cardinal.{u}) (X : Type u) (c : X → Cardinal.{u}) (K : Ideal X),
      μ.IsSingular → #X < μ → (∀ x, (c x).IsRegular) →
        (∀ x, c x < μ) → K.IsProper → (∀ ξ < μ, K.Eventually fun x => ξ < c x) →
          HasTrueCofinality (frame c K) (length (Order.succ μ)) := by
  refine ⟨fun h _ _ _ _ => h.tcf_of_tails,fun h μ hm => ?_⟩
  refine le_antisymm (csSup_le' (s := {τ | Represented μ μ.ord.cof τ}) ?_)
    (ppAt_bounds hm le_rfl).1
  rintro τ ⟨_,S,c,K,hS,_,ha,_,hk,he,hc⟩
  refine (unique_tcf c hc (h μ S c K hm (hS.trans_lt hm.cof_ord_lt) ha.regular ha.below hk ?_)).le
  intro ξ hξ
  obtain ⟨i,hi⟩ := ha.tend _ hξ
  exact K.eventually_mono (he i) hi

end InfinitaryCombinatorics.PCF
