import InfinitaryCombinatorics.InnerModel.ChartTransfer
import InfinitaryCombinatorics.InnerModel.CoreAlternatives
import InfinitaryCombinatorics.InnerModel.CoreBounds

/-! # Local structure and simultaneous charts at singular successors

The ambient successor is an actual parameter, not an internally computed
replacement. Under the Dodd–Jensen hypothesis the entire common region
has one of the two indicated presentations. The charts are in K, their
rows and proper initial segments are in the presented region.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)

set_predicate LocalCharts / localCharts_m (w a t H F G) in M using p, (kp_pair_l p), p.1 :=
  ⟪Dj_successor_region_d(w,a,t,H) ∧ Dj_core_d(w,H) ∧ CoreAlternatives(w,a,t,H) ∧
    Dj_core_d(w,F) ∧ Dj_core_d(w,G) ∧ RegionCharts(a,t,H,F,G)⟫

set_predicate SuccessorChartsLaw / successorChartsLaw_m () in M using p, (kp_pair_l p), p.1 :=
  ⟪∀ w a ν t, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(a) → Formula.satisfies_isCofinality_iff(ν,a) →
    ν ∈ a → hartogs_sat_l(t,a) → ∃ H F G, LocalCharts(w,a,t,H,F,G)⟫

end

section
variable (C : M.Models ZFC) {w : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z w
variable (hw : M.IsOmega w)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨w, dj_core_ordinal_l Z w (hw.isOrdinal k)⟩ : D.Domain)
include hw

/-- No covering assumption is needed once the successor in K is given. -/
theoremₛ localCharts_of_core {a t : D.Domain} (wa : M.mem w a.val)
    (ca : D.IsCardinal J a) (ht : D.IsHartogsNumber J t a) :
    ∃ H F G, LocalCharts k w a.val t.val H F G := by
  have im := dj_core_inner_l Z w
  have inf : D.IsInfiniteCardinal J o a :=
    ⟨ca, ZF.exists_inclusionInjection W J (ca.1.transitive o wa)⟩
  have ho := dj_core_omega_l Z hw
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) ho inf ht
  have at' := (ht.2 a ca.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have wt := ht.1.transitive a at' o wa
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W reg.isCardinal
  obtain_dep ⟨F, G, table⟩ := region_charts (dj_core_zfc_l C hw) ho reg wt hh ca ht
  exact ⟨H.val, F.val, G.val,
    (dj_successor_region_l Z hw).mpr ⟨a, t, H, rfl, rfl, rfl, ca, ht, hh⟩,
    H.property, alternatives_of_region C hw wa ca ht hh, F.property, G.property,
    regionCharts_image l k e im.inj im.full ht.1 table⟩

theoremₛ localCharts_of_singular {a t : M.Domain} (no : ¬ Im_measurable_d Z)
    (sing : M.IsSingularCardinal I a) (ht : M.IsHartogsNumber I t a) :
    ∃ H F G, LocalCharts k w a t H F G := by
  let b : D.Domain := ⟨a, dj_core_ordinal_l Z _ sing.1.1⟩
  let u : D.Domain := ⟨t, dj_core_ordinal_l Z _ ht.1⟩
  have next := dj_singular_successor_l C hw no (a := b) (t := u) sing ht
  exact localCharts_of_core C hw (dj_singular_uncountable_l Z hw sing)
    (dj_core_singular_l C hw no (a := b) sing).1 next

end

section
variable (p : M.Models KP) {w a t H F G : M.Domain}

/-- This conclusion is deliberately about *one* carrier for the whole
family. In the first branch it is the Jensen level itself. -/
theoremₛ chart_carrier (tab : LocalCharts p w a t H F G) :
    ∃ Y, M.MemberSubset H Y ∧
      ((∃ R, M.IsSetRelationOn (kp_pair_l p) R a ∧ Dj_core_d p w R ∧ Ja_value_d R t Y) ∨
        (∃ U, Dj_core_d p w Y ∧ Dj_core_d p w U ∧ Dj_iterable_d p t Y U)) ∧
      (∀ b, M.mem b t → ∃ P, M.mem P Y ∧ M.IsRestrictionOf (kp_pair_l p) P G b) ∧
      ∀ b, M.mem b t → (∃ z, M.mem z b) →
        ∃ g, M.mem g Y ∧ M.PairMember (kp_pair_l p) b g G ∧
          M.IsSetFunctionFromTo (kp_pair_l p) g a b ∧ M.IsSetSurjectiveOnto (kp_pair_l p) g a b := by
  have carrier : ∃ Y, M.MemberSubset H Y ∧
      ((∃ R, M.IsSetRelationOn (kp_pair_l p) R a ∧ Dj_core_d p w R ∧ Ja_value_d R t Y) ∨
        (∃ U, Dj_core_d p w Y ∧ Dj_core_d p w U ∧ Dj_iterable_d p t Y U)) := by
    rcases tab.2.2.1 with pred | ⟨Y, U, cy, cu, it, sub⟩
    · exact ⟨H, fun _ h => h, .inl pred⟩
    · exact ⟨Y, sub, .inr ⟨U, cy, cu, it⟩⟩
  obtain_dep ⟨Y, sub, cases⟩ := carrier
  have rows := tab.2.2.2.2.2
  refine ⟨Y, sub, cases, ?_, ?_⟩
  · intro b bt
    obtain_dep ⟨P, ph, cut⟩ := rows.2.1.2 b bt
    exact ⟨P, sub P ph, cut⟩
  · intro b bt ne
    obtain_dep ⟨g, gh, rest⟩ := chart_surjection p rows bt ne
    exact ⟨g, sub g gh, rest⟩

end

def successorCharts : Sentence := ⟨successorChartsLaw_m, successorChartsLaw_m_freeClosed⟩

theoremₛ successorCharts_iff (Z : M.Models ZF) :
    M.SatisfiesSentence successorCharts ↔ SuccessorChartsLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed successorCharts f).symm.trans
    (successorChartsLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ successorCharts_derives : Derives noMeasurableTheory successorCharts := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  apply (successorCharts_iff (ZFC.models_zf_l C)).mpr
  intro w a ν t hw ca cf na next
  exact localCharts_of_singular C hw no ⟨ca, ν, na, cf⟩ next

theoremₛ successorCharts_failure_derives :
    Derives ZFC (implication (negated successorCharts) innerMeasurable) :=
  lowerBound successorCharts_derives

end InfinitaryCombinatorics.DoddJensen
