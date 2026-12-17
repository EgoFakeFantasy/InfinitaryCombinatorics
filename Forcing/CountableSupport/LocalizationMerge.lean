import LocalizationFill
import StemChain

/-! The new slalom is an element of the original pool. Using it to
merge promises gives a common extension even at the reserve boundary. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
variable {ω n F G H : M.Domain}

variable {s A T b : M.Domain}

theoremₛ loc_read (ω s F : M.Domain) :
    Admits (M := M) locStemTest ω s F ↔ LocStem_d pairs ω s F := by
  unfold Admits locStemTest
  exact readₛ locStem_sat_l pairs Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push s).push F)
    (.bound 2) (.bound 1) .newest

include Z in
theoremₛ catch_read (ω p f : M.Domain) :
    Admits (M := M) catchTest ω p f ↔ Catch_d M ω p f := by
  unfold Admits catchTest
  exact readₛ catch_sat_l M Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push p).push f)
    (.bound 2) (.bound 1) .newest

theoremₛ loc_condition (hw : M.IsOmega ω)
    (pos : Order_d locStemTest catchTest pairs ω A T b)
    (hn : M.mem n ω) (sl : Slalom_d pairs ω s n) (room : Room_d pairs n F)
    (small : Finite_d pairs ω F) (good : ∀ f, M.mem f F → M.IsSetFunctionFromTo pairs f ω ω)
    {p} (code : KPair_d M p s F) : M.mem p A := by
  obtain_dep ⟨_,⟨Y,W,P,Q,py,prod,pp,pq,sp⟩,mem,_⟩ := pos
  refine (mem p).mpr ⟨(sp p).mpr ⟨s,(pp s).mpr ?_,F,(pq F).mpr ?_,code⟩,
    s,F,code,(loc_read Z ω s F).mpr ⟨⟨n,hn,sl,room⟩,small,good⟩⟩
  · obtain_dep ⟨U,pu,fn,_⟩ := sl
    intro v hv
    obtain_dep ⟨i,a,pa⟩ := fn.1.1 v hv
    have e : M.PairMember pairs i a s := ⟨v,pa,hv⟩
    exact (prod v).mpr ⟨i,(hw.isOrdinal kp).transitive.memberSubset hn i
      (fn.input_mem_of_pairMember e),a,(py a).mpr ((pu a).mp (fn.output_mem_of_pairMember e)),pa⟩
  intro f hf
  apply (pp f).mpr
  intro v hv
  have fn := good f hf
  obtain_dep ⟨i,a,pa⟩ := fn.1.1 v hv
  have e : M.PairMember pairs i a f := ⟨v,pa,hv⟩
  exact (prod v).mpr ⟨i,fn.input_mem_of_pairMember e,a,
    (py a).mpr ((hw.isOrdinal kp).transitive.memberSubset (fn.output_mem_of_pairMember e)),pa⟩

theoremₛ loc_merge (hw : M.IsOmega ω) (pos : Order_d locStemTest catchTest pairs ω A T b)
    {p q} (hp : M.mem p A) (hq : M.mem q A)
    (ps : KPair_d M p s F) (qs : KPair_d M q s G)
    (af : Admits (M := M) locStemTest ω s F) (ag : Admits (M := M) locStemTest ω s G) :
    Cmp_d M A T A p q := by
  obtain_dep ⟨⟨n,hn,sl,a⟩,sf,gf⟩ := (loc_read Z ω s F).mp af
  obtain_dep ⟨⟨l,_,⟨_,_,fn,_⟩,c⟩,sg,gg⟩ := (loc_read Z ω s G).mp ag
  have eq : l = n := by
    obtain_dep ⟨_,_,sn,_⟩ := sl
    exact Z.1.eq_of_same_members l n fun i => (fn.2.1 i).trans (sn.2.1 i).symm
  subst l
  obtainₛ H, un := ⟪F ∪ G⟫
  have bound := room_union Z hw sf sg a c un
  have small := ZF.finite_union_l pairs zf hw sf sg un
  have good : ∀ f, M.mem f H → M.IsSetFunctionFromTo pairs f ω ω :=
    fun f hf => ((un f).mp hf).elim (gf f) (gg f)
  obtain_dep ⟨m,hm,nm,room⟩ := enlarge Z hw hn small
  obtain_dep ⟨t,st,sub,digit⟩ := fill Z hw hn hm nm sl good bound
  obtain_dep ⟨r,rs⟩ := (pairs).total t H
  have hr := loc_condition Z hw pos hm st room small good rs
  obtain_dep ⟨_,_,_,_,edge,_⟩ := pos
  have below (x X) (hx : M.mem x A) (xs : KPair_d M x s X) (le : M.MemberSubset X H) :
      Entry_d M r x T := by
    refine (edge r x).mpr ⟨hr,hx,t,H,s,X,rs,xs,sub,le,?_⟩
    intro v hv
    exact (digit v hv).imp_right (fun d f hf => (catch_read Z ω v f).mpr (d f (le f hf)))
  exact ⟨r,⟨hr,fun e => KP.mem_irrefl_d kp A (e ▸ hr),
    below p F hp ps (fun x h => (un x).mpr (Or.inl h))⟩,
    below q G hq qs (fun x h => (un x).mpr (Or.inr h))⟩

end Stem
end InfinitaryCombinatorics.CountableSupport
