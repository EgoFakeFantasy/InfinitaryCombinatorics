import Formalizations.MeetingMADNegativeInner.DiamondGround
import YesMetaZFC.Model.Forcing.Ground.Regularity
import YesMetaZFC.SetTheory.Card.BoundedComparison

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- Strong limit cardinality is reflected downward through full membership
embeddings of ZFC models. The smaller power set need not be the larger one. -/
theorem image_strong_limit_down (CM : M.Models ZFC) (CN : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {κ : M.Domain}
    (reg : N.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e κ))
    (sl : N.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e κ)) :
    M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) κ := by
  let ZM := ZFC.models_zf_l CM
  let ZN := ZFC.models_zf_l CN
  let KM := ZF.modelsKP ZM
  let KN := ZF.modelsKP ZN
  let I := kp_pair_l KM
  let J := kp_pair_l KN
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b :=
    image_member_l e inj full
  have card := (image_regular_down_l ZM ZN e inj full reg).isCardinal
  refine ⟨card,fun α ha P hp => ?_⟩
  obtain ⟨Q,hQ⟩ := ZF.exists_powerSet ZN (e α)
  have smaller := sl.2 (e α) (mem.mpr ha) Q hQ
  have sub : N.MemberSubset (e P) Q := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (full P y).mp hy
    apply (hQ (e x)).mpr
    intro z hz
    obtain ⟨a,ha,rfl⟩ := (full x z).mp hz
    exact mem.mpr ((hp x).mp hx a ha)
  have no : ¬ M.CardinalLessOrEqual I κ P := by
    rintro ⟨f,hf⟩
    have fi := image_injection_l (hEN := ZN.1) (hPN := KP.exists_pair KN) e inj full hf
    obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection ZN J sub
    have back := ZF.exists_compositionInjection ZN J fi hg
    exact smaller.2 (ZF.equinumerous_of_cardinalLessOrEqual ZN J smaller.1 back)
  have forward : M.CardinalLessOrEqual I P κ := by
    obtain ⟨d,F,od,hF,onto⟩ := ZFC.ordinal_enum_l CM I P
    have P_d := ZF.ordinal_image_bound_l I ZM od
      (ZF.exists_inclusionInjection ZM I (fun _ hx => hx)) hF onto
    rcases KP.ordinal_trichotomy_l KM od card.1 with he | hdk | hkd
    · exact he ▸ P_d
    · obtain ⟨f,hf⟩ := P_d
      obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection ZM I (card.1.transitive d hdk)
      exact ZF.exists_compositionInjection ZM I hf hg
    · have kd := ZF.exists_inclusionInjection ZM I (od.transitive κ hkd)
      exact (ZF.bounded_compare_l I ZM od P_d kd).resolve_right no
  refine ⟨forward,fun eq => no ?_⟩
  obtain ⟨f,hf⟩ := eq.symm ZM I
  exact ⟨f,hf.1⟩

#print axioms image_strong_limit_down

end

end Formalizations.MeetingMADNegativeInner
