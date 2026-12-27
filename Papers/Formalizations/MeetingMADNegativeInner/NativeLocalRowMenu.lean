import Formalizations.MeetingMADNegativeInner.NativeNodeReadTable

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ExpMenus_d / expMenus_m (w J) in M using I :=
  ⟪∀ j ∈ w, ∀ V, entry_sat_l(j,V,J) →
    ∃ s B, Formula.satisfies_isSuccessor_iff(s,j) ∧ Formula.satisfies_isPowerSet_iff(B,s) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(V,B)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LocalRowMenu_d / localRowMenu_m (w A U K D C R H T e P x V J) in M using I :=
  ⟪(∃ i ∈ w, Formula.satisfies_isFunctionFromTo_iff(x,i,D) ∧
    ∃ k, entry_sat_l(i,k,K) ∧ ∃ r R₀, packetSuccRow_sat_l(w,D,T,x,R₀) ∧
      packetRow_sat_l(w,k,R₀) ∧ minRich_sat_l(w,A,U,k,r,R₀) ∧
      V ⊆ R₀ ∧ packetRow_sat_l(w,k,V) ∧ minRich_sat_l(w,A,U,k,r,V)) ∧
    Formula.satisfies_isFunctionFromTo_iff(J,w,P) ∧ expMenus_sat_l(w,J) ∧
    ∀ a ∈ V, ∀ j L, entry_sat_l(j,L,J) →
      ∀ y ∈ T, fseq_end_sat_l(w,y,x,a) →
        ∀ n, entry_sat_l(y,n,e) →
          (j ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(j,n)) →
          ∃ v ∈ L, ∃ Q ∈ C, NodeCone_d(T,y,Q) ∧ Narrow.decides_sat_l(C,R,H,j,v,Q)⟫

variable {w A U K D S C R H T t e b P : M.Domain}

theoremₛ local_row_menu_exists (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t)
    (addr : M.IsSetFunctionFromTo pairs e S w)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M b H)
    (bf : Narrow.Positive_d pairs w b)
    (reads : AllNodeReads_d M w C R H T t e)
    (pow : M.IsPowerSetOf P w) {x} (hx : M.mem x T) (tx : M.MemberSubset t x) :
    ∃ V J, LocalRowMenu_d pairs w A U K D C R H T e P x V J := by
  obtain_dep ⟨r,i,hi,fx,k,ik,R₀,row,card,min⟩ := tree.2.2.2.1 x hx tx
  obtain_dep ⟨P₀,B,prod,bf',bounded,dec⟩ :=
    node_packet_read_table Z hw space tree addr tab valid bf reads hx tx row
  obtain_dep ⟨V,J,sub,minV,jf,width,hit⟩ := selective_rich_slalom_native Z hw uf free select min pow prod bf' bf.1 bf.2 bounded
  have cardV : PacketRow_d pairs w k V := ⟨card.1,fun a ha => card.2 a (sub a ha)⟩
  refine ⟨V,J,⟨i,hi,fx,k,ik,r,R₀,row,card,min,sub,cardV,minV⟩,jf,?_,?_⟩
  · intro j hj V jV
    obtain_dep ⟨s,B,hs,hp,hc⟩ := width j V hj jV
    exact ⟨s,B,hs,hp,hc⟩
  intro a ha j L jL y hy ext n yn near
  obtain_dep ⟨v,hv,av⟩ := hit a ha j L jL
  obtain_dep ⟨Q,hQ,cone,read⟩ := dec a j v av y hy ext n yn
    near
  exact ⟨v,hv,Q,hQ,cone,read⟩

#print axioms local_row_menu_exists
end Formalizations.MeetingMADNegativeInner
