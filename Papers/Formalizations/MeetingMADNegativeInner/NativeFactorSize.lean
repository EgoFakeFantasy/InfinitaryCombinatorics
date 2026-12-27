import Formalizations.MeetingMADNegativeInner.NativePacketCountable
import Formalizations.MeetingMADNegativeInner.NativePacketTrunk
import Separative
import Formalizations.MeetingMADNegativeInner.NativePacketCone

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
variable {w A U K D S C R top κ P : M.Domain}

theoremₛ native_packet_separative
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (pos : PacketPoset_d pairs w A U K D S C R top) :
    Separative_d M C R := by
  intro p pc q qc cmp
  have edge := pos.2.2.2.1
  refine (edge p q).mpr ⟨pc,qc,?_⟩
  intro x xp
  obtain_dep ⟨s,bt⟩ := ((pos.2.1 p).mp pc).2
  obtain_dep ⟨V,v,vt,vp,xv,_⟩ := packet_cone_at Z hw space bt xp
  have vc := (pos.2.1 V).mpr ⟨vt.1.1,v,vt⟩
  obtain_dep ⟨Y,yc,yv,yq⟩ := cmp V vc ((edge V p).mpr ⟨vc,pc,vp⟩)
  obtain_dep ⟨u,yt⟩ := ((pos.2.1 Y).mp yc).2
  have vu := packet_trunk_le Z hw free space vt yt ((edge Y V).mp yv).2.2
  have xy := yt.1.2 u yt.2.1 x (bt.1.1 x xp) (fun z hz => vu z (xv z hz))
  exact ((edge Y q).mp yq).2.2 x xy

theoremₛ native_packet_size_le
    (hw : M.IsOmega w) (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (power : M.IsPowerSetOf P w) (cap : M.CardinalLessOrEqual pairs P κ) :
    M.CardinalLessOrEqual pairs C κ := by
  obtain_dep ⟨i,ii⟩ := native_packet_countable Z hw alphabet space
  obtain_dep ⟨W,pW⟩ := ZF.exists_powerSet zf S
  obtain_dep ⟨g,hg⟩ := ZF.power_injection_l pairs zf pW power ii
  obtain_dep ⟨h,hh⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset C W from fun x hx => (pW x).mpr ((pos.2.1 x).mp hx).1)
  obtain_dep ⟨k,hk⟩ := cap
  obtain_dep ⟨j,hj⟩ := ZF.exists_compositionInjection zf pairs hh hg
  exact ZF.exists_compositionInjection zf pairs hj hk

#print axioms native_packet_separative
#print axioms native_packet_size_le
end Formalizations.MeetingMADNegativeInner

