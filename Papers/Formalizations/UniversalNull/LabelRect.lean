import Formalizations.UniversalNull.RegularOccurrence
import Formalizations.UniversalNull.ForcedTest
import Formalizations.UniversalNull.RandomRectCover

/-! A condition witnesses an occurrence of a label when its second
component is contained in the reinterpretation of an old clopen set
on which its forest component already reads below the label. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Tagged_d / tagged_m (w P R p U t) in M using I₀ :=
  ⟪∀ y ∈ U, ∃ k ∈ w, ∃ x ∈ P, Prefix.unary_sat_l(w,k,x,y) ∧
    ∃ a, label_sat_l(p,k,x,a) ∧ entry_sat_l(a,t,R)⟫

set_predicate LabelRect_d / labelRect_m (w P R D V d A K t y) in M using I₀ :=
  ⟪∃ p s U u, kpair_sat_l(y,p,s) ∧ CantorMass.clopen_sat_l(w,P,U) ∧
    check_sat_l(d,U,u) ∧ rect_sat_l(D,V,A,K,u,p,s) ∧ Tagged_d(w,P,R,p,U,t)⟫

set_predicate LabelTable_d / labelTable_m (w P T R D V d A K C H) in M using I₀ :=
  ⟪∀ t y, entry_sat_l(t,y,H) ↔ t ∈ T ∧ y ∈ C ∧ LabelRect_d(w,P,R,D,V,d,A,K,t,y)⟫
end

theoremₛ label_table (w P T R D V d A K C : M.Domain) :
    ∃ H, LabelTable_d pairs w P T R D V d A K C H := by
  obtainₛ Q,un := ⟪T ∪ C⟫
  obtainₛ H,_rel,read := ⟪t,y ∈ Q | t ∈ T ∧ y ∈ C ∧ labelRect_sat_l(w,P,R,D,V,d,A,K,t,y)⟫ using pairs
  exact ⟨H,fun t y => (read t y).trans ⟨fun h => h.2.2,
    fun h => ⟨(un t).mpr (.inl h.1),(un y).mpr (.inr h.2.1),h⟩⟩⟩

variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)
include hw py sys

theoremₛ constant_key (hb : M.mem b T) (hk : M.mem k w) (ht : M.mem t T) :
    ∃ p, M.mem p D ∧ ∀ x, M.mem x P → Label_d M p k x t := by
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 k hk
  obtainₛ U,pn := ⟪𝒫(n)⟫
  obtainₛ I,slots := ⟪n × U⟫ using pairs
  obtainₛ f,ff,read := ⟪i ∈ I ↦ a ∈ T | a = t⟫ using pairs
  obtain_dep ⟨p,hp,level,row⟩ := install Z hw py hn pn slots sys hb ff
  refine ⟨p,hp,?_⟩
  intro x hx
  obtain_dep ⟨l,hl,y,key,_,xy⟩ := slot_exists Z pn slots sn.predecessor_mem x
  have hy := (slot_coords Z hw py hn pn slots hl key).2.2.2
  exact level.2 k hk y hy x hx (flip xy) t (row l hl k y key t ((read l t).mpr ⟨hl,rfl⟩))

include src hb ord top names pool step ck in
theoremₛ occur_at_key (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hk : M.mem k w) (ht : M.mem t T) :
    ∃ y, M.mem y C ∧ LabelRect_d pairs w P R D V d A K t y := by
  obtain_dep ⟨p,hp,constant⟩ := constant_key Z hw py sys hb hk ht
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 k hk
  obtain_dep ⟨U,sl⟩ := Prefix.slice_exists Z w P n k P
  have cl := Prefix.push_clopen Z hw py hn sl (CantorMass.full hw P)
  obtain_dep ⟨y,hy,ty⟩ := Prefix.attach Z hw py hn k w
  have pos : M.mem y U := (sl y).mpr ⟨hy,w,(py w).mpr (fun _ h => h),ty⟩
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf step.base U
  have nk := check_name_l M (check_range_l M zf) step.base ck
  obtain_dep ⟨s,r,pr,hr,rect⟩ := rectangle Z enum onto hw py ord step.base top names pool
    step ck nk cu nu cl ⟨y,pos⟩ hp
  refine ⟨r,hr,p,s,U,u,pr,cl,cu,rect,?_⟩
  intro a ha
  obtain_dep ⟨_,x,hx,xa⟩ := (sl a).mp ha
  exact ⟨k,hk,x,hx,⟨n,hn,sn,xa⟩,t,constant x hx,src.refl t ht⟩

omit hw py in
theoremₛ tagged_refine (ht : M.mem t T) (qp : ent q p V) (tag : Tagged_d pairs w P R p U t)
    (src : Cond_order_d M T R T) : Tagged_d pairs w P R q U t := by
  obtain ⟨hq,hp,ref⟩ := (sys.2.2 q p).mp qp
  intro y hy
  obtain_dep ⟨k,hk,x,hx,xy,a,pa,at'⟩ := tag y hy
  obtain_dep ⟨u,hu,qu⟩ := lookup Z sys.1 ((sys.2.1 q).mp hq).1 hk hx
  exact ⟨k,hk,x,hx,xy,u,qu,src.trans u a t hu
    (label_mem Z ((sys.2.1 p).mp hp).1 pa) ht (ref k hk x hx u a qu pa) at'⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
