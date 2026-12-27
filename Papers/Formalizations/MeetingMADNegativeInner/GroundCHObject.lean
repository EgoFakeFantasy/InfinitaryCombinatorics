import Formalizations.MeetingMADNegativeInner.ObjectNoMeasurable
import Formalizations.MeetingMADNegativeInner.NativeCHCardinal

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

namespace Formalizations.MeetingMADNegativeInner

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kp_pair_l (ZF.modelsKP zf)

/-- The *actual* CH witness in the chosen constructible ground,
obtained by extracting its genuine powerset and applying GCH at omega. -/
theorem ground_ch_object {w κ : M.Domain} (hw : M.IsOmega w)
    (one : M.IsHartogsNumber pairs κ w) (gch : GCH_d pairs) :
    ∃ P, M.IsPowerSetOf P w ∧ M.IsCardinalOf pairs κ P := by
  obtain ⟨P,power⟩ := ZF.exists_powerSet zf w
  obtain ⟨f,hf⟩ := Structure.Equinumerous.refl zf pairs w
  have wi : M.IsInfiniteCardinal pairs w w :=
    ⟨ZF.omega_cardinal_l pairs zf hw, f,hf.1⟩
  obtain ⟨F,hF⟩ := gch w w P κ hw wi power one
  exact ⟨P,power,CH_of_hartogs_bound Z hw one power ⟨F,hF.1⟩⟩

#print axioms ground_ch_object

end Formalizations.MeetingMADNegativeInner
