import Formalizations.UniversalNull.KeyRefinement
import Formalizations.UniversalNull.Branch

/-! The key depends on the new positive condition. Choose a front for
that key in the forest generic and then a cylinder from its terminal level. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)

include hw py src sys in
theoremₛ tagged_tube (hk : M.mem k w) (hn : M.mem n w) (sn : M.SuccessorOf n k)
    (hp : M.mem p D) (front : Front_d M P k E p)
    (hm : M.mem m w) (level : Level_d M w P b p m) (sum : M.IsOrdinalAddition pairs l n m)
    (ka : Agree_d M n k a) (cyl : Tube_d M P l a U) :
    ∃ t, M.mem t T ∧ M.mem t E ∧ Tagged_d pairs w P R p U t := by
  obtain_dep ⟨x,hx,xa⟩ := Prefix.strip Z hw py ka
  obtain_dep ⟨t,ht,xt⟩ := lookup Z sys.1 ((sys.2.1 p).mp hp).1 hk hx
  refine ⟨t,ht,front x hx t xt,?_⟩
  intro y hy
  have sub : M.MemberSubset n l := fun i hi =>
    ZF.ordinalAddition_left_member_mem_value zf pairs ((hw.isOrdinal kp).mem hn)
      ((hw.isOrdinal kp).mem hm) hi sum
  have ay := ((cyl y).mp hy).2
  obtain_dep ⟨v,hv,vy⟩ := Prefix.strip Z hw py (link ka (trim sub ay))
  have xv := (Prefix.agreement Z hw hn hm sum xa vy).mpr ay
  exact ⟨k,hk,v,hv,⟨n,hn,sn,vy⟩,t,level.2 k hk x hx v hv xv t xt,src.refl t ht⟩

variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)

include hw py src hb sys Z' inj all gen in
theoremₛ front_piece (dense : DenseLabels_d M T R E)
    {P' A' J' r' : N₁.Domain} (fact : Factor_d (pairing Z') J' A' P')
    (hr : N₁.mem r' A') :
    ∃ p U t, Ω p ∧ M.mem t T ∧ M.mem t E ∧ Clopen_d M w P U ∧
      Tagged_d pairs w P R p U t ∧
      ∃ v, Entry_d N₁ v r' J' ∧ InsideTree_d N₁ A' (ι w) (ι U) v := by
  have law := checked_law Z Z' ι inj all hw py
  obtain_dep ⟨w',hw',random,_⟩ := fact
  have eq := Z'.1.eq_of_same_members w' (ι w)
    (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
  subst w'
  obtain_dep ⟨k',n',v,hk',hn',succ,hv,vr,key⟩ := refine_key Z' law.1 random hr
  obtain_dep ⟨k,hk,rfl⟩ := (all w k').mp hk'
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  have sn := (image_successor_iff_l kp Z'.1 ι inj all).mpr succ
  obtain_dep ⟨p,gp,front⟩ := generic_front Z hw sys hk src hb gen dense
  have hp := (gen.proper p gp).1
  obtain_dep ⟨_,m,hm,lev⟩ := (sys.2.1 p).mp hp
  have wo := hw.isOrdinal kp
  obtain_dep ⟨l,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hm)
  have hl := ZF.ordinalAddition_mem_omega zf pairs hw hn hm sum
  have sub : M.MemberSubset n l := fun i hi =>
    ZF.ordinalAddition_left_member_mem_value zf pairs (wo.mem hn) (wo.mem hm) hi sum
  obtain_dep ⟨a,U,_,ka,cyl,s,sv,inside⟩ := old_tube Z Z' ι inj all hw py random hv hl sub key
  obtain_dep ⟨t,ht,te,tag⟩ := tagged_tube Z hw py src sys hk hn sn hp front hm lev sum ka cyl
  exact ⟨p,U,t,gp,ht,te,clopen_tube hl cyl,tag,s,
    random.2.2.1.trans s v r' inside.1 hv hr sv vr,inside⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
