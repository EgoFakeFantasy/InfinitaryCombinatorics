import InfinitaryCombinatorics.PCF.PpGeneratorTails
import InfinitaryCombinatorics.PCF.StrongSpectrum
import InfinitaryCombinatorics.PCF.NormalSpectrum

/-!
# A local form of the successor product theorem

Only the value of pp at the single singular cardinal μ is used here.
In particular there is no assumption on pp below μ. The original ideal
may concentrate on a small support in a much larger ambient product.

The strict Γ-spectrum conclusion gives the minimal-pp instance of the
size stability phenomenon in Shelah, Sh:E12, Note 6.12. The local
cofinal families are used in the two-hull argument of Sh:430, Claim 1.1.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ θ τ : Cardinal.{u}} {S : Set I}

/-- On a progressive domain, a μ⁺ generator contains a final segment
of the labels, even if a bounded piece has a larger spectrum. -/
theorem progressive_tcf_of_minimal_pp (hm : μ.IsSingular)
    (hμ : pseudopower μ = Order.succ μ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (ha : ∀ i, a i < μ)
    (hj : J.IsProper) (he : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    HasTrueCofinality (frame a J) (length (Order.succ μ)) := by
  have hs (ξ) (hξ : ξ < μ) : ∃ i ∈ (univ : Set I), ξ < a i ∧ a i < μ := by
    by_contra hn
    exact hj.not_eventually_of_forall_not
      (fun i hi => hn ⟨i,trivial,hi,ha i⟩) (he ξ hξ)
  obtain ⟨ν,hl,hu,hν⟩ := cofinal_support_pp hm hr hs
  obtain rfl := le_antisymm (hu.trans_eq hμ) hl
  obtain ⟨U,hU,_,ht⟩ := hν
  obtain ⟨B,hB⟩ := progressive_generator hr hp
    (show Possible a (Order.succ μ) from ⟨isRegular_succ hm.aleph0_le,U,hU,ht⟩)
  obtain ⟨ξ,hξ,hb⟩ := hB.tail_of_minimal_pp hm hr hp hμ
  exact (hB.tcf_of_eventually hr hp hj (below_le_of_tails hm hr he)
    (J.eventually_mono (he ξ hξ) fun i hi => hb i hi (ha i))).2

/-- Neither the ambient index set nor its range of labels needs to
be bounded in μ. A single large set suffices for both bounds. -/
theorem tcf_of_minimal_pp_on (hm : μ.IsSingular)
    (hμ : pseudopower μ = Order.succ μ) (hr : ∀ i, (a i).IsRegular)
    (hj : J.IsProper) (he : ∀ ξ < μ, J.Eventually fun i => ξ < a i)
    (hs : #S < μ) (ha : ∀ i ∈ S, a i < μ) (hl : J.Eventually (· ∈ S)) :
    HasTrueCofinality (frame a J) (length (Order.succ μ)) := by
  let T := {i | i ∈ S ∧ #S < a i}
  have ht : J.Eventually (· ∈ T) := J.eventually_and hl (he _ hs)
  have hk : (J.restrictAlong (Subtype.val : T → I)).IsProper := by
    intro hn
    exact hj (J.subset_small (J.union_small hn ht) fun i _ =>
      or_iff_not_imp_right.mpr fun hx => ⟨⟨i,not_not.mp hx⟩,rfl,trivial⟩)
  have hcard : #T ≤ #S := mk_le_mk_of_subset fun _ hi => hi.1
  apply (tcf_iff_restrict hr hj (isRegular_succ hm.aleph0_le) ht).mpr
  refine progressive_tcf_of_minimal_pp hm hμ (fun i => hr i.val)
    (fun i => hcard.trans_lt i.property.2) (fun i => ha i.val i.property.1) hk ?_
  intro ξ hξ
  apply J.subset_small (he ξ hξ)
  rintro _ ⟨i,rfl,hi⟩
  exact hi

/-- No restriction to an ultrafilter, no thinning of the product,
and no order, injectivity or progressivity assumption on its factors. -/
theorem tcf_of_minimal_pp (hm : μ.IsSingular)
    (hμ : pseudopower μ = Order.succ μ) (hi : #I < μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ)
    (hj : J.IsProper) (he : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    HasTrueCofinality (frame a J) (length (Order.succ μ)) :=
  tcf_of_minimal_pp_on (S := univ) hm hμ hr hj he
    ((mk_set_le _).trans_lt hi) (fun i _ => ha i) (J.eventually_of_forall fun _ => trivial)

/-- Conversely, testing all small products at a single μ suffices. -/
theorem minimal_pp_iff_all_tails (hm : μ.IsSingular) :
    pseudopower μ = Order.succ μ ↔
    ∀ (X : Type u) (c : X → Cardinal.{u}) (K : Ideal X), #X < μ →
      (∀ x, (c x).IsRegular) → (∀ x, c x < μ) → K.IsProper →
      (∀ ξ < μ, K.Eventually fun x => ξ < c x) →
      HasTrueCofinality (frame c K) (length (Order.succ μ)) := by
  refine ⟨fun h _ _ _ => tcf_of_minimal_pp hm h,fun h => ?_⟩
  refine le_antisymm (csSup_le' (s := {τ | Represented μ μ.ord.cof τ}) ?_)
    (ppAt_bounds hm le_rfl).1
  rintro τ ⟨_,T,c,K,hT,_,ha,_,hk,he,hc⟩
  refine (unique_tcf c hc (h T c K (hT.trans_lt hm.cof_ord_lt) ha.regular ha.below hk ?_)).le
  intro ξ hξ
  obtain ⟨i,hi⟩ := ha.tend _ hξ
  exact K.eventually_mono (he i) hi

/-- The entire strict spectrum, including its empty parameter range.
In particular the size cutoff θ = μ is allowed. -/
theorem gammaRepresentable_iff_of_minimal_pp (hm : μ.IsSingular)
    (hμ : pseudopower μ = Order.succ μ) (hθ : θ ≤ μ) :
    GammaRepresentable μ θ σ τ ↔
      σ ≤ μ.ord.cof ∧ μ.ord.cof < θ ∧ τ = Order.succ μ := by
  constructor
  · intro h
    obtain ⟨hlo,hhi⟩ := h.cof_bounds
    obtain ⟨_,_,_,X,b,K,hX,_,hr,_,ha,hj,_,he,ht,_⟩ := h
    exact ⟨hlo,hhi,unique_tcf b ht
      (tcf_of_minimal_pp hm hμ (hX.trans_le hθ) hr ha hj he)⟩
  rintro ⟨hlo,hhi,rfl⟩
  exact GammaRepresentable.succ hm hlo hhi

theorem ppGammaStrict_of_minimal_pp (hm : μ.IsSingular)
    (hμ : pseudopower μ = Order.succ μ) (hθ : θ ≤ μ)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ppGammaStrict μ θ σ = Order.succ μ :=
  le_antisymm (csSup_le' fun _ h =>
    ((gammaRepresentable_iff_of_minimal_pp hm hμ hθ).mp h).2.2.le)
    (ppGammaStrict_lower hm hlo hhi)

/-- A family in the original product which works on the prescribed
support. The cutoff may depend on the input section. There is no
unboundedness assumption on the labels of the support. -/
theorem support_family_of_minimal_pp (hm : μ.IsSingular)
    (hμ : pseudopower μ = Order.succ μ) (hr : ∀ i, (a i).IsRegular)
    (hs : #S < μ) (ha : ∀ i ∈ S, a i < μ) :
    ∃ d : Point (Order.succ μ) → Section a, ∀ v : Section a,
      ∃ x, ∃ ξ < μ, ∀ i ∈ S, ξ < a i → v i ≤ d x i := by
  let K := (boundedTags a hm.pos).localize (· ∈ S)
  by_cases hk : K.IsProper
  · have he (ξ) (hξ : ξ < μ) : K.Eventually fun i => ξ < a i :=
      ⟨ξ,hξ,fun _ hi => le_of_not_gt hi.1⟩
    have hl : K.Eventually (· ∈ S) := ⟨0,hm.pos,fun _ hi => (hi.1 hi.2).elim⟩
    obtain ⟨s⟩ := (tcf_of_minimal_pp_on hm hμ hr hk he hs ha hl).hasScaleWitness
    refine ⟨s.seq,fun v => ?_⟩
    obtain ⟨x,ξ,hξ,hb⟩ := s.cofinal v
    exact ⟨x,ξ,hξ,fun i hi hgt => le_of_not_gt fun h =>
      hgt.not_ge (hb i ⟨h.not_ge,hi⟩)⟩
  have hb : (boundedTags a hm.pos).Small (· ∈ S) :=
    not_not.mp (fun h => hk ((Ideal.localize_isProper_iff _ _).mpr h))
  obtain ⟨ξ,hξ,hb⟩ := hb
  exact ⟨fun _ i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩,fun _ =>
    ⟨Ordinal.ToType.mk ⟨0,(isRegular_succ hm.aleph0_le).ord_pos⟩,
      ξ,hξ,fun i hi hgt => (hgt.not_ge (hb i hi)).elim⟩⟩

end InfinitaryCombinatorics.PCF
