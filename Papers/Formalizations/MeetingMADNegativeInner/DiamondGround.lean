import Formalizations.MeetingMADNegativeInner.MinimalGroundForcing
import DiamondExistence
import YesMetaZFC.SetTheory.InnerModel.GCH.Model
import YesMetaZFC.SetTheory.Ideal.StationaryLimit
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

/-- Actual model-language Jensen diamond at internal ω₂ on cofinality ω₁,
with both cardinals chosen as the two successive Hartogs numbers. -/
theorem internal_diamond_omega2 {M : Structure} (C : M.Models ZFC)
    (vl : M.SatisfiesSentence Axioms.vl_axiom) :
    let Z := ZFC.models_zf_l C
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ om w1 w2 S,
      M.IsOmega om ∧
      M.IsHartogsNumber I w1 om ∧ M.IsHartogsNumber I w2 w1 ∧
      M.IsRegularCardinal I w1 ∧ M.IsRegularCardinal I w2 ∧
      Oc_stationary_d w2 S ∧
      (∀ i, M.mem i S ↔ M.mem i w2 ∧ M.IsCofinality I w1 i) ∧
      Diamond.Exists_d w2 S := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨om, hw⟩ := ZF.exists_omega Z
  have wc := ZF.omega_cardinal_l I Z hw
  have wi : M.IsInfiniteCardinal I om om :=
    ⟨wc, ZF.exists_inclusionInjection Z I (fun _ hx => hx)⟩
  obtain ⟨w1, h1⟩ := ZF.exists_hartogsNumber Z I om
  have w01 : M.mem om w1 := (h1.2 om wc.1).mpr wi.2
  have r1 := ZFC.hartogs_regular_l I C hw wi h1
  have i1 : M.IsInfiniteCardinal I om w1 :=
    ⟨r1.isCardinal, ZF.exists_inclusionInjection Z I (r1.isCardinal.1.transitive om w01)⟩
  obtain ⟨w2, h2⟩ := ZF.exists_hartogsNumber Z I w1
  have w12 : M.mem w1 w2 := (h2.2 w1 r1.isCardinal.1).mpr
    (ZF.exists_inclusionInjection Z I (fun _ hx => hx))
  have r2 := ZFC.hartogs_regular_l I C hw i1 h2
  have w02 := r2.isCardinal.1.transitive w1 w12 om w01
  obtain ⟨S, st, spec⟩ := Oc_club_d.cofinal_stationary_l C hw w02 r2 r1 w12
    (oc_self_club_l r2.isLimitOrdinal)
  have L : M.Models ZFL := ⟨Z.1, by
    intro s hs
    cases hs with
    | zf h => exact Z.2 _ h
    | constructible => exact vl⟩
  have d := (Diamond.statement_iff Z).mp (Diamond.statement_models L)
    om w2 S hw ⟨r2.isCardinal, w02⟩ r2 st
  exact ⟨om,w1,w2,S,hw,h1,h2,r1,r2,st,spec,d⟩

/-- The actual native ground can simultaneously have GCH, the specialized
internal diamond sequence above ω₁, and the unconditional same-height
no-measurable preservation under every actual generic extension. -/
theorem exists_l_diamond_ground_preserving_no_inner_measurable :
    ∃ W : WFWorld,
      W.M.SatisfiesSentence Axioms.vl_axiom ∧
      GCH_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l W.zfc))) ∧
      (let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l W.zfc))
       ∃ om w1 w2 S,
        W.M.IsOmega om ∧
        W.M.IsHartogsNumber I w1 om ∧ W.M.IsHartogsNumber I w2 w1 ∧
        W.M.IsRegularCardinal I w1 ∧ W.M.IsRegularCardinal I w2 ∧
        Oc_stationary_d w2 S ∧
        (∀ i, W.M.mem i S ↔ W.M.mem i w2 ∧ W.M.IsCofinality I w1 i) ∧
        Diamond.Exists_d w2 S) ∧
      ¬ Im_measurable_d (ZFC.models_zf_l W.zfc) ∧
      ∀ {B R z : W.M.Domain} {G : W.M.Domain → Prop}
        (O : YesMetaZFC.Model.Forcing.Internal.Cond_order_d W.M B R z)
        (hG : YesMetaZFC.Model.Forcing.Internal.Generic_d W.M B R z G),
        ¬ Im_measurable_d (ZFC.models_zf_l
          (YesMetaZFC.Model.Forcing.Internal.preserves_zfc_l O W.zfc hG)) := by
  obtain ⟨W, vl, no, preserve⟩ := exists_l_ground_preserving_no_inner_measurable
  exact ⟨W,vl,js_gch_l (ZFC.models_zf_l W.zfc) vl,
    internal_diamond_omega2 W.zfc vl, no, @preserve⟩

#print axioms internal_diamond_omega2
#print axioms exists_l_diamond_ground_preserving_no_inner_measurable

end

end Formalizations.MeetingMADNegativeInner
