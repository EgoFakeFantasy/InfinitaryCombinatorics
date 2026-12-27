import Formalizations.MeetingMADNegativeInner.NativePacketLocalize
import Formalizations.MeetingMADNegativeInner.NativeBlockRecoding
import Formalizations.MeetingMADNegativeInner.NativePacketCountable
import Formalizations.MeetingMADNegativeInner.SelectiveSupplyNative

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w A U K D S C R top a W : M.Domain}

/-- Genuine native table capture for arbitrary old finite alphabets and
unbounded finite widths. The localizer and block-recoding arguments
are both actual in the arbitrary ZFC model. -/
theoremₛ native_packet_capture
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (test : Narrow.Test_d pairs w a W) :
    Narrow.Captures M w a W C R := by
  obtain_dep ⟨e,addr⟩ := native_packet_countable Z hw alphabet space
  obtain_dep ⟨c,cost,fixed⟩ := packet_fixed_width_capture Z hw sel.free.ultra
    sel.free.infinite sel.ramsey space arity addr pos
  obtain_dep ⟨positive,h,width,slalom⟩ := test
  exact native_captures_of_fixed_width Z hw cost fixed positive width slalom

#print axioms native_packet_capture
end Formalizations.MeetingMADNegativeInner
