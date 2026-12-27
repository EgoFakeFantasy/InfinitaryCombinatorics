import Formalizations.MeetingMADNegativeInner.NativeFrontCode
import Formalizations.MeetingMADNegativeInner.NativePacketGroundBranch
import Formalizations.MeetingMADNegativeInner.NativePacketCone
import Formalizations.MeetingMADNegativeInner.NativePacketTop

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
variable {w A U K D S C R top T B s Q : M.Domain}

theoremₛ native_front_stop_weaken {B'}
    (sub : M.MemberSubset B B')
    (front : PacketFront_d pairs w A U K D S T B s Q) :
    PacketFront_d pairs w A U K D S T B' s Q := by
  refine ⟨front.1,front.2.1,?_⟩
  intro g bg
  obtain_dep ⟨i,hi,u,uq,ur,su,Y,yb,yt,bt,before,desc⟩ := front.2.2 g bg
  exact ⟨i,hi,u,uq,ur,su,Y,sub Y yb,yt,bt,before,desc⟩

/-- The actual leaf set of a front is predense below the whole refined
condition. This uses the model's DC branch theorem before taking a
literal stronger cone, not a generic branch supplied by a caller. -/
theoremₛ native_front_predense
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (front : PacketFront_d pairs w A U K D S T B s Q)
    {r} (rc : M.mem r C) (rq : M.MemberSubset r Q) :
    ∃ Y, M.mem Y B ∧ M.mem Y C ∧
      ∃ p, M.mem p C ∧ M.MemberSubset p r ∧ M.MemberSubset p Y := by
  obtain_dep ⟨v,bt⟩ := ((pos.2.1 r).mp rc).2
  obtain_dep ⟨g,bg,vg⟩ := packet_ground_branch_through Z hw free space bt bt.2.1
  have bq : PacketBranch_d pairs w D Q g :=
    ⟨bg.1,fun i hi => by
      obtain_dep ⟨x,xr,rest⟩ := bg.2 i hi
      exact ⟨x,rq x xr,rest⟩⟩
  obtain_dep ⟨i,hi,u,uq,ur,su,Y,yb,yt,ybt,before,desc⟩ := front.2.2 g bq
  have ur' := native_branch_restriction Z hw bg i hi u ur
  obtain_dep ⟨p,t,pt,pr,ut,comp⟩ := packet_cone_at Z hw space bt ur'
  have py : M.MemberSubset p Y := by
    intro x xp
    rcases comp x xp with xu | ux
    · exact ybt.1.2 u ybt.2.1 x (pt.1.1 x xp) xu
    exact (desc x ux).mp (rq x (pr x xp))
  exact ⟨Y,yb,(pos.2.1 Y).mpr ⟨ybt.1.1,u,ybt⟩,p,
    (pos.2.1 p).mpr ⟨pt.1.1,t,pt⟩,pr,py⟩

#print axioms native_front_predense
end Formalizations.MeetingMADNegativeInner
