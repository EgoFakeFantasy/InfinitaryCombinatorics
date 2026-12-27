import Formalizations.MeetingMADNegativeInner.NativeTraceTailTokens

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate TraceTokenRead_d / traceTokenRead_m (J X n o s S v) in M :=
  ⟪∃ i ∈ n, ∃ L g b p B q t, L ⊆ i ∧ CantorMass.agree_sat_l(i,L,S) ∧
    entry_sat_l(i,g,J) ∧ entry_sat_l(L,b,g) ∧ kpair_sat_l(p,i,b) ∧ p ∈ X ∧
    (∀ x, x ∈ B ↔ x ∈ S ∧ i ∈ x) ∧ kpair_sat_l(q,b,B) ∧ kpair_sat_l(t,i,q) ∧
    ((i ∈ S ∧ kpair_sat_l(v,s,t)) ∨ (i ∉ S ∧ kpair_sat_l(v,o,t)))⟫

/-- An actual finite binary level whose words each hit a selected
prefix injects into two copies of the literal numerator token set.
The missing bit at the selected prefix length is retained by the tag. -/
theorem trace_words_token_injection {w K J X n T A I V o s : M.Domain}
    (hw : M.IsOmega w) (hn : M.mem n w)
    (book : TraceDecodeBook_d pairs w K J)
    (mass : SourceMass_d M X n T)
    (sub : ∀ S, M.mem S A → M.MemberSubset S n)
    (hit : ∀ S, M.mem S A → ∃ i, M.mem i n ∧ TraceHit_d M J X i S)
    (prodV : M.IsCartesianProduct pairs V I T)
    (op : M.mem o I) (sp : M.mem s I) (ne : o ≠ s) :
    M.CardinalLessOrEqual pairs A V := by
  classical
  let ρ := (((((Definable.nilEnv J).push J).push X).push n).push o).push s
  let φ : BinarySchema 5 := {code := closedₛ traceTokenRead_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read S v : φ.denote ρ S v ↔ TraceTokenRead_d M J X n o s S v :=
    readₛ traceTokenRead_sat_l M Z.1 ((ρ.push S).push v)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=A) (Y:=V) (by
    intro S hS
    obtain_dep ⟨i,hi,L,g,b,p,Li,LS,ig,Lb,pair,px⟩ := hit S hS
    obtainₛ B,bl := ⟪x ∈ S | i ∈ x⟫
    obtain_dep ⟨q,bB⟩ := pairs.total b B
    obtain_dep ⟨t,it⟩ := pairs.total i q
    have tt := (mass t).mpr ⟨i,hi,b,B,q,⟨p,px,pair⟩,
      fun x hx => sub S hS x ((bl x).mp hx).1,fun x hx => ((bl x).mp hx).2,bB,it⟩
    by_cases bit : M.mem i S
    · obtain_dep ⟨v,vt⟩ := pairs.total s t
      exact ⟨v,(prodV v).mpr ⟨s,sp,t,tt,vt⟩,(read S v).mpr
        ⟨i,hi,L,g,b,p,B,q,t,Li,LS,ig,Lb,pair,px,bl,bB,it,.inl ⟨bit,vt⟩⟩⟩
    · obtain_dep ⟨v,vt⟩ := pairs.total o t
      exact ⟨v,(prodV v).mpr ⟨o,op,t,tt,vt⟩,(read S v).mpr
        ⟨i,hi,L,g,b,p,B,q,t,Li,LS,ig,Lb,pair,px,bl,bB,it,.inr ⟨bit,vt⟩⟩⟩)
  refine ⟨f,fn,?_⟩
  intro S S' v Sv S'v
  obtain_dep ⟨i,hi,L,g,b,p,B,q,t,Li,LS,ig,Lb,pair,px,bl,bB,it,h⟩ :=
    (read S v).mp (law S v Sv)
  obtain_dep ⟨i',hi',L',g',b',p',B',q',t',Li',LS',ig',Lb',pair',px',bl',bB',it',h'⟩ :=
    (read S' v).mp (law S' v S'v)
  have both : t = t' ∧ (M.mem i S ↔ M.mem i' S') := by
    rcases h with ⟨h,vt⟩ | ⟨h,vt⟩ <;> rcases h' with ⟨hh,vt'⟩ | ⟨hh,vt'⟩
    · exact ⟨(kpair_injective_l M vt vt').2,⟨fun _ => hh,fun _ => h⟩⟩
    · exact (ne (kpair_injective_l M vt' vt).1).elim
    · exact (ne (kpair_injective_l M vt vt').1).elim
    · exact ⟨(kpair_injective_l M vt vt').2,⟨fun x => (h x).elim,fun x => (hh x).elim⟩⟩
  obtain ⟨et,bit⟩ := both
  subst t'
  obtain ⟨ei,eq⟩ := kpair_injective_l M it it'
  subst i'
  subst q'
  obtain ⟨eb,eB⟩ := kpair_injective_l M bB bB'
  subst b'
  subst B'
  obtain_dep ⟨G,iG,⟨k,P,ik,pow,bij⟩,unique⟩ := book i ((hw.isOrdinal kp).transitive n hn i hi)
  have eg := unique g ig
  have eg' := unique g' ig'
  subst g
  subst g'
  have eL := bij.1.2 L L' b Lb Lb'
  subst L'
  apply Z.1.eq_of_same_members
  intro x
  by_cases xn : M.mem x n
  · rcases (hw.members_areOrdinals kp n hn).compare_eq_l Z.1 xn hi with eq | xi | ix
    · exact eq ▸ bit
    · exact (LS x xi).symm.trans (LS' x xi)
    · exact ⟨fun e => ((bl' x).mp ((bl x).mpr ⟨e,ix⟩)).1,
        fun e => ((bl x).mp ((bl' x).mpr ⟨e,ix⟩)).1⟩
  · exact ⟨fun e => (xn (sub S (fn.input_mem_of_pairMember Sv) x e)).elim,
      fun e => (xn (sub S' (fn.input_mem_of_pairMember S'v) x e)).elim⟩

#print axioms trace_words_token_injection
end Formalizations.MeetingMADNegativeInner