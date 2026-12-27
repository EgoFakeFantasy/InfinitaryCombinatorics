import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.BoundedComparison

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- CH's internal upper-bound form gives the exact internal cardinal
representative of the powerset of ω. This is the interface required
by selective supply in every arbitrary intermediate model. -/
theorem CH_of_hartogs_bound {w κ P : M.Domain} (_hw : M.IsOmega w)
    (one : M.IsHartogsNumber pairs κ w) (power : M.IsPowerSetOf P w)
    (cap : M.CardinalLessOrEqual pairs P κ) : M.IsCardinalOf pairs κ P := by
  obtain ⟨μ,c⟩ := ZFC.cardinal_rep_l pairs Z P
  have eq : μ = κ := by
    rcases KP.ordinal_trichotomy_l kp c.1.1 one.1 with e | lt | gt
    · exact e
    · obtain ⟨F,hF⟩ := c.2.symm zf pairs
      obtain ⟨G,hG⟩ := (one.2 μ c.1.1).mp lt
      have le := ZF.exists_compositionInjection zf pairs hF.1 hG
      have hc := ZF.cardinalLess_powerSet zf pairs power
      exact (hc.2 (ZF.equinumerous_of_cardinalLessOrEqual zf pairs hc.1 le)).elim
    · obtain ⟨F,hF⟩ := c.2
      obtain ⟨G,hG⟩ := cap
      exact (ZF.cardinal_not_le_member_l pairs zf c.1 gt
        (ZF.exists_compositionInjection zf pairs hF.1 hG)).elim
  exact eq ▸ c

end Formalizations.MeetingMADNegativeInner
