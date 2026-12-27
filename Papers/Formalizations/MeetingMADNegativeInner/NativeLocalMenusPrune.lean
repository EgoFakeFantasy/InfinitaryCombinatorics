import Formalizations.MeetingMADNegativeInner.NativeLocalRowMenu

/-! Simultaneous actual row choices and one literal same-rank
pruning for the full internally countable tree. -/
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
set_predicate LocalRowPair_d / localRowPair_m (w A U K D C R H T e P x z) in M using I :=
  ⟪∃ V J, kpair_sat_l(z,V,J) ∧ localRowMenu_sat_l(w,A,U,K,D,C,R,H,T,e,P,x,V,J)⟫

variable {w A U K D S C R H T t e b P : M.Domain}

theoremₛ local_row_menus_prune (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (tree : BudgetTree_d pairs w A U K D S T t)
    (addr : M.IsSetFunctionFromTo pairs e S w)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M b H)
    (bf : Narrow.Positive_d pairs w b)
    (reads : AllNodeReads_d M w C R H T t e)
    (pow : M.IsPowerSetOf P w) :
    ∃ Q X P₁ P₂ F G, BudgetTree_d pairs w A U K D S Q t ∧ M.MemberSubset Q T ∧
      (∀ x, M.mem x X ↔ M.mem x T ∧ M.MemberSubset t x) ∧
      M.IsSetFunctionFromTo pairs F X P₁ ∧ M.IsSetFunctionFromTo pairs G X P₂ ∧
      (∀ x V J, Entry_d M x V F → Entry_d M x J G →
        LocalRowMenu_d pairs w A U K D C R H T e P x V J) ∧
      ∀ x, M.mem x Q → M.MemberSubset t x →
        ∃ V, Entry_d M x V F ∧ PacketSuccRow_d pairs w D Q x V := by
  obtain_dep ⟨P₁,pow₁⟩ := ZF.exists_powerSet zf D
  obtain_dep ⟨B,prodB⟩ := ZF.exists_cartesianProduct zf pairs w P
  obtain_dep ⟨P₂,pow₂⟩ := ZF.exists_powerSet zf B
  obtain_dep ⟨B',prod'⟩ := ZF.exists_cartesianProduct zf pairs P₁ P₂
  obtainₛ X,xlaw := ⟪x ∈ T | t ⊆ x⟫
  let ρ := (((((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push C).push R).push H).push T).push e).push P
  let φ : BinarySchema 11 := {code := closedₛ localRowPair_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have law x z : φ.denote ρ x z ↔ LocalRowPair_d pairs w A U K D C R H T e P x z :=
    readₛ localRowPair_sat_l pairs Z.1 ((ρ.push x).push z) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E,ef,selectedE⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := B') (by
    intro x hx
    obtain ⟨xt,tx⟩ := (xlaw x).mp hx
    obtain_dep ⟨V,J,h⟩ := local_row_menu_exists Z hw uf free select space tree addr tab valid bf reads pow xt tx
    obtain_dep ⟨z,zVJ⟩ := pairs.total V J
    obtain_dep ⟨i,hi,fx,k,ik,r,R₀,row,card,min,sub,cardV,minV⟩ := h.1
    have vd : M.mem V P₁ := (pow₁ V).mpr (fun a ha => ((row a).mp (sub a ha)).1)
    have jd : M.mem J P₂ := (pow₂ J).mpr (fun v hv => by
      obtain_dep ⟨j,L,pair⟩ := h.2.1.1.1 v hv
      have jL : Entry_d M j L J := ⟨v,pair,hv⟩
      exact (prodB v).mpr ⟨j,h.2.1.input_mem_of_pairMember jL,L,h.2.1.output_mem_of_pairMember jL,pair⟩)
    exact ⟨z,(prod' z).mpr ⟨V,vd,J,jd,zVJ⟩,(law x z).mpr ⟨V,J,zVJ,h⟩⟩)
  obtainₛ F,ff,fLaw := ⟪x ∈ X ↦ V ∈ P₁ | ∃ z J, entry_sat_l(x,z,E) ∧ kpair_sat_l(z,V,J)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨z,hz,xz⟩ := ef.2.2 x hx
    obtain_dep ⟨V,vP,J,jP,zVJ⟩ := (prod' z).mp hz
    exact ⟨V,z,J,xz,zVJ⟩
  case unique =>
    rintro x _ V V' ⟨z,J,xz,zVJ⟩ ⟨z',J',xz',zVJ'⟩
    exact (kpair_injective_l M zVJ (ef.1.2 x z' z xz' xz ▸ zVJ')).1
  case bound =>
    rintro x V hx ⟨z,J,xz,zVJ⟩
    obtain_dep ⟨V',vP,J',jP,zVJ'⟩ := (prod' z).mp (ef.output_mem_of_pairMember xz)
    exact (kpair_injective_l M zVJ' zVJ).1 ▸ vP
  obtainₛ G,gf,gLaw := ⟪x ∈ X ↦ J ∈ P₂ | ∃ z V, entry_sat_l(x,z,E) ∧ kpair_sat_l(z,V,J)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨z,hz,xz⟩ := ef.2.2 x hx
    obtain_dep ⟨V,vP,J,jP,zVJ⟩ := (prod' z).mp hz
    exact ⟨J,z,V,xz,zVJ⟩
  case unique =>
    rintro x _ J J' ⟨z,V,xz,zVJ⟩ ⟨z',V',xz',zVJ'⟩
    exact (kpair_injective_l M zVJ (ef.1.2 x z' z xz' xz ▸ zVJ')).2
  case bound =>
    rintro x J hx ⟨z,V,xz,zVJ⟩
    obtain_dep ⟨V',vP,J',jP,zVJ'⟩ := (prod' z).mp (ef.output_mem_of_pairMember xz)
    exact (kpair_injective_l M zVJ' zVJ).2 ▸ jP
  have menus x V J (xV : Entry_d M x V F) (xJ : Entry_d M x J G) :
      LocalRowMenu_d pairs w A U K D C R H T e P x V J := by
    obtain_dep ⟨z,J',xz,zVJ'⟩ := ((fLaw x V).mp xV).2
    obtain_dep ⟨z',V',xz',zV'J⟩ := ((gLaw x J).mp xJ).2
    obtain_dep ⟨V'',J'',zVJ,hh⟩ := (law x z).mp (selectedE x z xz)
    have e₁ := kpair_injective_l M zVJ zVJ'
    have e₂ := kpair_injective_l M zVJ (ef.1.2 x z' z xz' xz ▸ zV'J)
    exact e₁.1 ▸ e₂.2 ▸ hh
  have chosen x (xt : M.mem x T) (tx : M.MemberSubset t x) :
      ∃ V, Entry_d M x V F ∧ M.MemberSubset V D ∧
        ∀ a, M.mem a V → ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x a := by
    have hx := (xlaw x).mpr ⟨xt,tx⟩
    obtain_dep ⟨V,hV,xV⟩ := ff.2.2 x hx
    obtain_dep ⟨J,hJ,xJ⟩ := gf.2.2 x hx
    obtain_dep ⟨i,hi,fx,k,ik,r,R₀,row,card,min,sub,cardV,minV⟩ := (menus x V J xV xJ).1
    exact show ∃ V, Entry_d M x V F ∧ M.MemberSubset V D ∧
        ∀ a, M.mem a V → ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x a from
      ⟨V,xV,fun a ha => ((row a).mp (sub a ha)).1,
        fun a ha => ((row a).mp (sub a ha)).2⟩
  have same x V (xt : M.mem x T) (tx : M.MemberSubset t x) (xV : Entry_d M x V F)
      i k r R₀ (hi : M.mem i w) (fx : M.IsSetFunctionFromTo pairs x i D) (ik : Entry_d M i k K)
      (row : PacketSuccRow_d pairs w D T x R₀) (card : PacketRow_d pairs w k R₀)
      (min : MinRich_d pairs w A U k r R₀) : PacketRow_d pairs w k V ∧ MinRich_d pairs w A U k r V := by
    obtain_dep ⟨J,_,xJ⟩ := gf.2.2 x ((xlaw x).mpr ⟨xt,tx⟩)
    obtain_dep ⟨i',hi',fx',k',ik',r',R',row',card',min',sub,cardV,minV⟩ := (menus x V J xV xJ).1
    have ei : i'=i := fx'.2.1.eq Z.1 fx.2.1
    subst i'
    have ek := arity.1.2 i k' k ik' ik
    subst k'
    have eR := packet_succ_row_unique Z row' row
    subst R'
    have er := minRich_unique Z hw min' min
    subst r'
    exact ⟨cardV,minV⟩
  obtain_dep ⟨Q,hQ,sub,rows⟩ := native_prune_rows_same Z hw space tree ⟨X,ff⟩ chosen same
  exact ⟨Q,X,P₁,P₂,F,G,hQ,sub,xlaw,ff,gf,menus,rows⟩

#print axioms local_row_menus_prune
end Formalizations.MeetingMADNegativeInner
