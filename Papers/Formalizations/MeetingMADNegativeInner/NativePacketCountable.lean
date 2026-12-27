import Formalizations.MeetingMADNegativeInner.NativePacketTop
import HullFinite
import Formalizations.MeetingMADNegativeInner.NativeDyadicOne

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w D S : M.Domain}

theoremₛ native_packet_countable (hw : M.IsOmega w)
    (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S) :
    M.CardinalLessOrEqual pairs S w := by
  obtain_dep ⟨F,count,bound⟩ := RowQuotient.finite_requests Z hw
  have sub : M.MemberSubset D F := by
    intro Q qd
    obtain ⟨qw,fin⟩ := (alphabet Q).mp qd
    obtain_dep ⟨n,hn,qn⟩ := (fe_fin_iff_bound_l pairs zf hw qw).mp fin
    exact bound Q n hn qn
  exact ZF.countable_fseq_l pairs zf hw
    (CantorMass.trans Z (CantorMass.inc Z sub) count) space

#print axioms native_packet_countable
end Formalizations.MeetingMADNegativeInner

