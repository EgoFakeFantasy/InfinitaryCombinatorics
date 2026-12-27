import Formalizations.MeetingMADNegativeInner.ConsistencyGround
import Formalizations.MeetingMADNegativeInner.ArbitraryGroundForcing

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.Jensen

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

/-- Complete CONSISTENCY-RELATIVE initial-ground and no-inner-measurable
preservation source. The premise is exactly the library's original ZFC
syntactic consistency (not existence of a WF/CTM or an inaccessible).
The actual negative forcing iteration remains a separate obligation. -/
theorem exists_countable_l_diamond_ground_preserving_no_inner_measurable_of_consistency
    (hcon : Consistent ZFC) :
    ∃ (M : Structure.{0}) (C : M.Models ZFC),
      (∃ e : Nat → M.Domain, Function.Surjective e) ∧
      M.SatisfiesSentence Axioms.vl_axiom ∧
      GCH_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ∧
      (let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
       ∃ om w1 w2 S,
        M.IsOmega om ∧
        M.IsHartogsNumber I w1 om ∧ M.IsHartogsNumber I w2 w1 ∧
        M.IsRegularCardinal I w1 ∧ M.IsRegularCardinal I w2 ∧
        Oc_stationary_d w2 S ∧
        (∀ i, M.mem i S ↔ M.mem i w2 ∧ M.IsCofinality I w1 i) ∧
        Diamond.Exists_d w2 S) ∧
      ¬ Im_measurable_d (ZFC.models_zf_l C) ∧
      ∀ {B R z : M.Domain} {G : M.Domain → Prop}
        (O : Cond_order_d M B R z) (hG : Generic_d M B R z G),
        ¬ Im_measurable_d (ZFC.models_zf_l (preserves_zfc_l O C hG)) := by
  obtain ⟨M,C,vl,no,e,he⟩ := countable_l_noTransitiveZfc_of_consistency hcon
  have im : Im_d (M := M) (N := M) id :=
    ⟨fun _ _ h => h,fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨x,h,eq⟩ => eq ▸ h⟩,
      fun a _ => ⟨a,rfl⟩⟩
  exact ⟨M,C,⟨e,he⟩,vl,js_gch_l (ZFC.models_zf_l C) vl,
    internal_diamond_omega2 C vl,no_inner_measurable_of_constructible_ground C C vl no id im,
    fun O hg => l_ground_forcing_no_inner_measurable C vl no O hg⟩

#print axioms exists_countable_l_diamond_ground_preserving_no_inner_measurable_of_consistency

end

end Formalizations.MeetingMADNegativeInner
