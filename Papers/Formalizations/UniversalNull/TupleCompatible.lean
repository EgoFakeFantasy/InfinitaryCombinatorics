import Formalizations.UniversalNull.TuplePositive

/-! The same old point witnesses compatibility at every input.
Each individual track may have its own decoding cylinder. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)
variable (sys : System_d pairs w P X K L a B R)
variable (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M b w Q)
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
include labels rows sys

theoremₛ tuple_refine (hf : M.mem f D) (qp : ent q p R) (tag : TupleTags_d pairs w P E J L p Y f) :
    TupleTags_d pairs w P E J L q Y f := by
  intro c hc x cx
  obtain_dep ⟨U,cl,tu,sub⟩ := tag c hc x cx
  exact ⟨U,cl,tagged_refine Z sys (((rows.1 f).mp hf).output_mem_of_pairMember cx) qp tu labels,sub⟩

include step in
theoremₛ tuple_raise (hf : M.mem f D) (hg : M.mem g D) (fg : ent f g V)
    (hx : M.mem x C) (rect : TupleRect_d pairs w P E J L B R b A Q f x) :
    TupleRect_d pairs w P E J L B R b A Q g x := by
  obtain_dep ⟨p,s,Y,u,xp,cl,cu,hit,tag⟩ := rect
  have hp := ((two_step_mem_l step xp).mp hx).2.1.1
  refine ⟨p,s,Y,u,xp,cl,cu,hit,?_⟩
  intro c hc y cy
  obtain_dep ⟨d,hd,cd⟩ := ((rows.1 f).mp hf).2.2 c hc
  obtain_dep ⟨U,clu,tu,sub⟩ := tag c hc d cd
  refine ⟨U,clu,?_,sub⟩
  intro v hv
  obtain_dep ⟨k,hk,r,hr,rv,z,pz,zd⟩ := tu v hv
  exact ⟨k,hk,r,hr,rv,z,pz,labels.trans z d y (label_mem Z ((sys.2.1 p).mp hp).1 pz) hd
    (((rows.1 g).mp hg).output_mem_of_pairMember cy) zd (((rows.2 f g).mp fg).2.2 c hc d y cd cy)⟩

include hw py index ord names step ck in
theoremₛ tuple_compatible (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hf : M.mem f D) (hg : M.mem g D) (hx : M.mem x C) (hy : M.mem y C)
    (fx : TupleRect_d pairs w P E J L B R b A Q f x)
    (gy : TupleRect_d pairs w P E J L B R b A Q g y)
    (common : cmp x y) : Cmp_d M D V D f g := by
  obtain_dep ⟨p,s,U,u,xp,cl,cu,hit,tag⟩ := fx
  obtain_dep ⟨p',s',Y,v,yp,cl',cv,hit',tag'⟩ := gy
  obtain_dep ⟨q,hq,qp,qp',z,zu,zy⟩ := common_rectangle Z ord names step ck enum onto hx hy
    xp cl cu hit yp cl' cv hit' common
  have one := tuple_refine Z labels rows sys hf qp tag
  have two := tuple_refine Z labels rows sys hg qp' tag'
  apply rows_compatible Z rows hf hg
  intro c hc i j ci cj
  obtain_dep ⟨I,_,ti,sub⟩ := one c hc i ci
  obtain_dep ⟨A,_,tj,sub'⟩ := two c hc j cj
  obtain_dep ⟨r,hr,tr⟩ := read_track Z py index c z
  exact common_label Z hw py sys hq ti tj (sub z zu r hr tr) (sub' z zy r hr tr)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
