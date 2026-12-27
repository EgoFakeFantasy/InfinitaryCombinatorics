import Formalizations.MeetingMADNegativeInner.NativePacketTree
import Formalizations.MeetingMADNegativeInner.RichTwo

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))

variable {w A U K D S P Q t v : M.Domain}

/-- A literal stronger condition cannot have a strictly earlier
trunk: its two genuinely distinct rich children would then both
be initial segments of the old single trunk. -/
theorem packet_trunk_le (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (space : Fseq_space_d pairs w D S)
    (old : BudgetTree_d pairs w A U K D S P t)
    (new : BudgetTree_d pairs w A U K D S Q v)
    (sub : M.MemberSubset Q P) : M.MemberSubset t v := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨r,rank⟩ := new.2.2.2.1 v new.2.1 (fun _ h => h)
  obtain_dep ⟨n,hn,fv,k,nk,R,row,_,min⟩ := rank
  obtain_dep ⟨a,b,ha,hb,ne⟩ := richAt_two_packets Z hw free min.1
  obtain_dep ⟨_,u,hu,au⟩ := (row a).mp ha
  obtain_dep ⟨_,x,hx,bx⟩ := (row b).mp hb
  have htS := old.1.1 t old.2.1
  have up := sub u hu
  have xp := sub x hx
  have ut := native_child_contains Z hw space htS au no (or_comm.mp ((old.2.2.1 u up).2))
  have xt := native_child_contains Z hw space htS bx no (or_comm.mp ((old.2.2.1 x xp).2))
  have ia := (Fseq_end_d.entries_l pairs Z.1 au fv.2.1 n a).mpr (.inr ⟨rfl,rfl⟩)
  have ib := (Fseq_end_d.entries_l pairs Z.1 bx fv.2.1 n b).mpr (.inr ⟨rfl,rfl⟩)
  obtain_dep ⟨_,_,ft⟩ := (space t).mp htS
  obtain_dep ⟨aa,pa,ha⟩ := ia
  obtain_dep ⟨bb,pb,hb⟩ := ib
  exact ne (ft.1.2 n a b ⟨aa,pa,ut aa ha⟩ ⟨bb,pb,xt bb hb⟩)

end Formalizations.MeetingMADNegativeInner