import Formalizations.MeetingMADNegativeInner.RichMenu

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Combinatorics
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- The nonempty raw ordinal tail and the infinite carrier give two
different lifted packets. In particular a rich row is never a singleton. -/
theoremₛ richAt_two_packets {w A U k r S : M.Domain} (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (h : RichAt_d pairs w A U k r S) :
    ∃ Q0 Q1, M.mem Q0 S ∧ M.mem Q1 S ∧ Q0 ≠ Q1 := by
  obtain_dep ⟨T,Y,F,d⟩ := (richAt_data Z).mp h
  have tsub : M.MemberSubset T k := fun z hz => ((d.tail z).mp hz).1
  have ko := (hw.isOrdinal kp).mem d.hk
  obtain_dep ⟨m,g,hm,hg⟩ := ZF.bounded_cardinal_l pairs zf ko
    (ZF.exists_inclusionInjection zf pairs tsub)
  have hmk : M.mem m k ∨ m = k := by
    rcases KP.ordinal_trichotomy_l kp hm.1 ko with e | lt | gt
    · exact Or.inr e
    · exact Or.inl lt
    · obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs tsub
      have hle := ZF.exists_compositionInjection zf pairs hg.1 hj
      exact (ZF.cardinal_not_le_member_l pairs zf hm gt hle).elim
  have hmw : M.mem m w := hmk.elim (fun hh => (hw.isOrdinal kp).transitive k d.hk m hh)
    (fun e => e.symm ▸ d.hk)
  have hn : ¬ M.CardinalLessOrEqual pairs Y m := fun hh => free Y d.large ⟨m,hmw,hh⟩
  obtain_dep ⟨p,hp,hs⟩ := bl_ordinal_packet_l pairs zf (hw.isOrdinal kp) hm.1 d.ynat hn
  have eq : M.Equinumerous pairs m T := ⟨g,hg⟩
  have htp : M.Equinumerous pairs T p := (eq.symm zf pairs).trans zf pairs hs
  obtain_dep ⟨f,hf⟩ := hs.symm zf pairs
  have fp : Finite_d pairs w p := ⟨m,hmw,f,hf.1⟩
  obtainₛ V,cut := ⟪x ∈ Y | x ∉ p⟫
  have infV : ¬ Finite_d pairs w V := by
    intro fv
    obtain_dep ⟨Z',un⟩ := KP.exists_unionOfTwo kp V p
    have fy := ZF.finite_union_l pairs zf hw fv fp un
    apply free Y d.large
    apply ZF.finite_subset_l pairs zf fy
    intro x hx
    exact (un x).mpr ((Classical.em (M.mem x p)).elim Or.inr
      (fun h => .inl ((cut x).mpr ⟨hx,h⟩)))
  have hV : M.MemberSubset V w := fun x hx => d.ynat x ((cut x).mp hx).1
  have hn' : ¬ M.CardinalLessOrEqual pairs V m := fun hh => infV ⟨m,hmw,hh⟩
  obtain_dep ⟨p',hp',hs'⟩ := bl_ordinal_packet_l pairs zf (hw.isOrdinal kp) hm.1 hV hn'
  have htp' : M.Equinumerous pairs T p' := (eq.symm zf pairs).trans zf pairs hs'
  have hp'Y : M.MemberSubset p' Y := fun x hx => ((cut x).mp (hp' x hx)).1
  obtain_dep ⟨Q0,hQ0,_,_,pQ0,_⟩ := d.lift p hp htp
  obtain_dep ⟨Q1,hQ1,_,_,_,bound⟩ := d.lift p' hp'Y htp'
  have rT : M.mem r T := (d.tail r).mpr ⟨d.hr,KP.mem_irrefl_d kp r⟩
  obtain_dep ⟨f',ff⟩ := htp
  obtain_dep ⟨x,hxp,_⟩ := ff.1.1.2.2 r rT
  have hxY := hp x hxp
  refine ⟨Q0,Q1,hQ0,hQ1,?_⟩
  intro e
  have hxQ : M.mem x Q1 := e ▸ pQ0 x hxp
  rcases bound x hxQ with hx | ⟨a,ha,hxa⟩
  · exact ((cut x).mp (hp' x hx)).2 hxp
  · exact d.disjoint x hxY a ha hxa

end Formalizations.MeetingMADNegativeInner

