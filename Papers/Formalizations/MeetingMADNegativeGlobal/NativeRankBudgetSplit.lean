import Formalizations.MeetingMADNegativeGlobal.NativePoisonTransport

namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W f g f' : M.Domain}

/-- If each new rank is bounded by its fixed finite row arity and is
a union of two old-budget-bounded pieces, the whole new rank sequence
has an actual dyadic budget. No external finite arithmetic. -/
theorem dyadic_budget_of_rank_split (hw : M.IsOmega w)
    (grid : DyadicGrid_d pairs w K W)
    (bf : DyadicBudget_d pairs w f) (bg : DyadicBudget_d pairs w g)
    (fn : M.IsSetFunctionFromTo pairs f' w w)
    (cap : ∀ i k r, Entry_d M i k K → Entry_d M i r f' → M.MemberSubset r k)
    (split : ∀ i r s t, Entry_d M i r f → Entry_d M i s g → Entry_d M i t f' →
      RowSplitBound_d pairs t r s) : DyadicBudget_d pairs w f' := by
  obtain_dep ⟨X,gX⟩ := rank_grid_exists Z w hw fn
  have sub : M.MemberSubset X W := by
    intro p hp
    obtain_dep ⟨i,hi,t,a,it,at',key⟩ := (gX p).mp hp
    obtain_dep ⟨k,hk,ik⟩ := grid.1.2.2 i hi
    exact (grid.2.2 p).mpr ⟨i,hi,k,a,ik,cap i k t ik it a at',key⟩
  have small : DyadicSmall_d pairs w K W X := by
    apply dyadic_small_of_row_split Z hw grid sub bf bg
    intro i k r s ik ir is
    obtain_dep ⟨t,ht,it⟩ := fn.2.2 i (grid.1.input_mem_of_pairMember ik)
    obtain_dep ⟨U,V,un,cu,cv⟩ := split i r s t ir is it
    have sec := rank_grid_section Z w hw fn gX it
    refine ⟨t,U,V,?_,un,cu,cv⟩
    intro a
    constructor
    · intro ha
      obtain_dep ⟨aw,p,hp,key⟩ := (sec a).mp ha
      exact ⟨cap i k t ik it a ha,p,hp,key⟩
    · rintro ⟨ak,p,hp,key⟩
      have kw := grid.1.output_mem_of_pairMember ik
      exact (sec a).mpr ⟨(hw.isOrdinal kp).transitive k kw a ak,p,hp,key⟩
  obtain_dep ⟨C,hC,bound⟩ := (dyadic_small_iff_source_budget Z hw grid sub).mp small
  refine ⟨fn,C,hC,?_⟩
  intro n hn
  obtain_dep ⟨T,P,H,code,pow,prod,le⟩ := bound n hn
  exact ⟨T,P,H,(source_mass_rank_iff Z w hw hn fn gX).mp code,pow,prod,le⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RankSplitChoice_d / rankSplitChoice_m (f g f' i Q) in M using I :=
  ⟪∃ r s t U V, entry_sat_l(i,r,f) ∧ entry_sat_l(i,s,g) ∧ entry_sat_l(i,t,f') ∧
    (∀ a, a ∈ t ↔ a ∈ U ∨ a ∈ V) ∧ Formula.satisfies_cardinalLessOrEqual_iff(U,r) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(V,s) ∧ kpair_sat_l(Q,U,V)⟫

/-- Completely generic row split: no relationship to a canonical
arity function is needed. The split is an actual set-indexed row book,
so all finite numerators, including nonstandard ones, are controlled. -/
theorem dyadic_budget_of_arbitrary_rank_split (hw : M.IsOmega w)
    (bf : DyadicBudget_d pairs w f) (bg : DyadicBudget_d pairs w g)
    (fn : M.IsSetFunctionFromTo pairs f' w w)
    (split : ∀ i r s t, Entry_d M i r f → Entry_d M i s g → Entry_d M i t f' →
      RowSplitBound_d pairs t r s) : DyadicBudget_d pairs w f' := by
  obtain_dep ⟨X,gX⟩ := rank_grid_exists Z w hw fn
  obtain_dep ⟨F,gF⟩ := rank_grid_exists Z w hw bf.1
  obtain_dep ⟨G,gG⟩ := rank_grid_exists Z w hw bg.1
  have xgrid := dyadic_grid_point_bound Z w hw fn gX
  have fgrid := dyadic_grid_point_bound Z w hw bf.1 gF
  have ggrid := dyadic_grid_point_bound Z w hw bg.1 gG
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct zf pairs P P
  let ψ : BinarySchema 3 := {code := closedₛ rankSplitChoice_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let env := (((Definable.nilEnv f).push f).push g).push f'
  have read i Q : ψ.denote env i Q ↔ RankSplitChoice_d pairs f g f' i Q := by
    simp only [ψ,schema_eval,rankSplitChoice_sat_l pairs Z.1]
    rfl
  obtain_dep ⟨J,jf,law⟩ := ZFC.uniformize_formula_l pairs Z ψ env (X:=w) (Y:=D) (by
    intro i hi
    obtain_dep ⟨r,hr,ir⟩ := bf.1.2.2 i hi
    obtain_dep ⟨s,hs,is⟩ := bg.1.2.2 i hi
    obtain_dep ⟨t,ht,it⟩ := fn.2.2 i hi
    obtain ⟨U,V,un,cu,cv⟩ := split i r s t ir is it
    have Usub : M.MemberSubset U w := fun a ha =>
      (hw.isOrdinal kp).transitive t ht a ((un a).mpr (.inl ha))
    have Vsub : M.MemberSubset V w := fun a ha =>
      (hw.isOrdinal kp).transitive t ht a ((un a).mpr (.inr ha))
    obtain_dep ⟨Q,key⟩ := pairs.total U V
    exact ⟨Q,(prod Q).mpr ⟨U,(pow U).mpr Usub,V,(pow V).mpr Vsub,key⟩,
      (read i Q).mpr ⟨r,s,t,U,V,ir,is,it,un,cu,cv,key⟩⟩)
  obtainₛ Y,ycut := ⟪p ∈ X | splitLeftPoint_sat_l(J,p)⟫
  obtainₛ V,vcut := ⟪p ∈ X | splitRightPoint_sat_l(J,p)⟫
  have data i (hi : M.mem i w) : ∃ Q r s t U V,
      Entry_d M i Q J ∧ Entry_d M i r f ∧ Entry_d M i s g ∧ Entry_d M i t f' ∧
      M.IsUnionOfTwo t U V ∧ M.CardinalLessOrEqual pairs U r ∧
      M.CardinalLessOrEqual pairs V s ∧ KPair_d M Q U V := by
    obtain_dep ⟨Q,hQ,iQ⟩ := jf.2.2 i hi
    obtain ⟨r,s,t,U,V,ir,is,it,un,cu,cv,key⟩ := (read i Q).mp (law i Q iQ)
    exact ⟨Q,r,s,t,U,V,iQ,ir,is,it,un,cu,cv,key⟩
  have cover : M.IsUnionOfTwo X Y V := by
    intro p
    constructor
    · intro hp
      obtain_dep ⟨i,hi,t,a,it,ha,key⟩ := (gX p).mp hp
      obtain_dep ⟨Q,r,s,t',U,V',iQ,ir,is,it',un,cu,cv,key'⟩ := data i hi
      have eq := fn.1.2 i t' t it' it
      subst t'
      exact ((un a).mp ha).imp (fun h => (ycut p).mpr ⟨hp,i,a,Q,U,V',key,iQ,key',h⟩)
        (fun h => (vcut p).mpr ⟨hp,i,a,Q,U,V',key,iQ,key',h⟩)
    · exact fun h => h.elim (fun h => ((ycut p).mp h).1) (fun h => ((vcut p).mp h).1)
  have ygrid p hp := xgrid p ((ycut p).mp hp).1
  have vgrid p hp := xgrid p ((vcut p).mp hp).1
  have left i (hi : M.mem i w) : ∃ j, DyadicRowInject_d pairs w Y F i j := by
    obtain_dep ⟨Q,r,s,t,U,V',iQ,ir,is,it,un,cu,cv,key⟩ := data i hi
    have sec a : M.mem a U ↔ M.mem a w ∧ ∃ p, M.mem p Y ∧ KPair_d M p i a := by
      constructor
      · intro ha
        have at' := (un a).mpr (.inl ha)
        have aw := (hw.isOrdinal kp).transitive t (fn.output_mem_of_pairMember it) a at'
        obtain_dep ⟨p,pa⟩ := pairs.total i a
        exact ⟨aw,p,(ycut p).mpr ⟨(gX p).mpr ⟨i,hi,t,a,it,at',pa⟩,i,a,Q,U,V',pa,iQ,key,ha⟩,pa⟩
      · rintro ⟨aw,p,py,pa⟩
        obtain_dep ⟨_,i',a',Q',U',V'',pa',iq',key',ha⟩ := (ycut p).mp py
        obtain ⟨ei,ea⟩ := kpair_injective_l M pa' pa
        subst i'
        subst a'
        have eq := jf.1.2 i Q' Q iq' iQ
        subst Q'
        have eq := (kpair_injective_l M key' key).1
        exact eq ▸ ha
    obtain ⟨j,jj⟩ := cu
    exact ⟨j,U,r,sec,rank_grid_section Z w hw bf.1 gF ir,jj⟩
  have right i (hi : M.mem i w) : ∃ j, DyadicRowInject_d pairs w V G i j := by
    obtain_dep ⟨Q,r,s,t,U,V',iQ,ir,is,it,un,cu,cv,key⟩ := data i hi
    have sec a : M.mem a V' ↔ M.mem a w ∧ ∃ p, M.mem p V ∧ KPair_d M p i a := by
      constructor
      · intro ha
        have at' := (un a).mpr (.inr ha)
        have aw := (hw.isOrdinal kp).transitive t (fn.output_mem_of_pairMember it) a at'
        obtain_dep ⟨p,pa⟩ := pairs.total i a
        exact ⟨aw,p,(vcut p).mpr ⟨(gX p).mpr ⟨i,hi,t,a,it,at',pa⟩,i,a,Q,U,V',pa,iQ,key,ha⟩,pa⟩
      · rintro ⟨aw,p,pv,pa⟩
        obtain_dep ⟨_,i',a',Q',U',V'',pa',iq',key',ha⟩ := (vcut p).mp pv
        obtain ⟨ei,ea⟩ := kpair_injective_l M pa' pa
        subst i'
        subst a'
        have eq := jf.1.2 i Q' Q iq' iQ
        subst Q'
        have eq := (kpair_injective_l M key' key).2
        exact eq ▸ ha
    obtain ⟨j,jj⟩ := cv
    exact ⟨j,V',s,sec,rank_grid_section Z w hw bg.1 gG is,jj⟩
  have fFn := bf.1
  have gFn := bg.1
  have source_left : SourceBudget_d pairs w Y := by
    obtain_dep ⟨_,C,hC,bound⟩ := bf
    refine ⟨C,hC,?_⟩
    intro n hn
    obtain_dep ⟨T,P,H,code,pow,prod,le⟩ := bound n hn
    obtain_dep ⟨U,hU⟩ := source_mass_exists Z w hw hn ygrid
    have hT := (source_mass_rank_iff Z w hw hn fFn gF).mpr code
    exact ⟨U,P,H,hU,pow,prod,CantorMass.trans Z
      (source_mass_transport Z w hw hn ygrid left hU hT) le⟩
  have source_right : SourceBudget_d pairs w V := by
    obtain_dep ⟨_,C,hC,bound⟩ := bg
    refine ⟨C,hC,?_⟩
    intro n hn
    obtain_dep ⟨T,P,H,code,pow,prod,le⟩ := bound n hn
    obtain_dep ⟨U,hU⟩ := source_mass_exists Z w hw hn vgrid
    have hT := (source_mass_rank_iff Z w hw hn gFn gG).mpr code
    exact ⟨U,P,H,hU,pow,prod,CantorMass.trans Z
      (source_mass_transport Z w hw hn vgrid right hU hT) le⟩
  obtain_dep ⟨C,hC,bound⟩ := source_budget_union Z hw cover xgrid source_left source_right
  refine ⟨fn,C,hC,?_⟩
  intro n hn
  obtain_dep ⟨T,P,H,code,pow,prod,le⟩ := bound n hn
  exact ⟨T,P,H,(source_mass_rank_iff Z w hw hn fn gX).mp code,pow,prod,le⟩

#print axioms dyadic_budget_of_arbitrary_rank_split
#print axioms dyadic_budget_of_rank_split
end Formalizations.MeetingMADNegativeGlobal
