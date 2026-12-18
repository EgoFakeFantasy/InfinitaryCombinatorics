import PromiseMeet

/-! The Fréchet property for a fixed stem and a common bound on side size. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

/-- A guarded condition witnesses the Fréchet property. An extension
may have enlarged its side, but compatibility only tests its new stem
against the old promises of the term selected in the sequence. -/
theoremₛ linked (hw : M.IsOmega w) (pos : Order_d C R pairs w A T b)
    (pre : Preord_d M A T) (side : HighSide pairs C R w) (freeSide : FreeSide.{u} C)
    (hm : M.mem m w) (sub : M.MemberSubset X A)
    (piece : ∀ p, M.mem p X → Piece_d pairs m s p)
    (build : ∀ {U J L}, Free pairs w U → Sequence pairs w s →
      Ranked pairs C w A m s J L → Guarded M R w A m s L U) :
    Frechet.Linked_d pairs w A T X := by
  refine ⟨sub,fun J fn => ?_⟩
  obtain_dep ⟨L,ranked⟩ := rank Z pos sub piece fn
  obtain_dep ⟨U,filter⟩ := free Z hw
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨_,_,_,F,_,_,ok,_⟩ := ranked.row o ho
  obtain_dep ⟨q,hq,G,qs,guards⟩ := build filter (side s F ok).1 ranked
  refine ⟨q,hq,fun r hr rq n hn => ?_⟩
  have data := pos
  obtain_dep ⟨_,_,mem,_,edge,_⟩ := data
  obtain_dep ⟨_,_,t,H,s',G',rt,qs',st,_,legal⟩ := (edge r q).mp rq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qs qs'
  obtain_dep ⟨t',H',rt',valid⟩ := ((mem r).mp hr).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rt rt'
  have seq := (side t H valid).1
  obtain_dep ⟨k,hk,nk,clear⟩ := meet Z hw filter hm seq guards legal hn
  obtain_dep ⟨p,hp,kp',B,I,ps,_,ki,inj⟩ := ranked.row k hk
  refine ⟨k,hk,nk,p,kp',?_⟩
  obtain_dep ⟨z,zt⟩ := (pairs).total t B
  have hz := replace_stem Z hw pos side hp ps seq zt
  have zp : Entry_d M z p T := by
    refine (edge z p).mpr ⟨hz,hp,t,B,s,B,zt,ps,st,fun _ h => h,fun v hv => ?_⟩
    by_cases old : M.mem v s
    · exact .inl old
    refine .inr (fun f hf => ?_)
    obtain_dep ⟨a,ha,fa⟩ := inj.1.2.2 f hf
    exact Classical.byContradiction fun no => clear v hv old a ha ⟨I,f,ki,fa,no⟩
  obtain_dep ⟨u,ur,uz⟩ := compatible Z freeSide hw pos hr hz rt zt
  exact ⟨u,ur,pre.2 u z p ur.1 hz hp uz zp⟩

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
