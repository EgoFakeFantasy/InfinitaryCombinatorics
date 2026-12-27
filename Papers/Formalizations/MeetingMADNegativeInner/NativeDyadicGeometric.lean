import Formalizations.MeetingMADNegativeInner.NativeDyadicSlice
import MassPieces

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
set_predicate StageToken_d / stageToken_m (F Cut n j p) in M :=
  ⟪∃ g l, entry_sat_l(j,g,F) ∧ entry_sat_l(j,l,Cut) ∧
    dyadicToken_sat_l(g,n,p) ∧ ¬prefixToken_sat_l(l,p)⟫

/-- All the stage contributions inject into disjoint first-one slices. -/
theoremₛ geometric_stage_cover {w F Cut n X P : M.Domain} (hw : M.IsOmega w)
    (hn : M.mem n w) (pow : M.IsPowerSetOf P n)
    (ff : M.IsSetFunction pairs F) (fc : M.IsSetFunction pairs Cut)
    (small : ∀ j g l, M.mem j w → Entry_d M j g F → Entry_d M j l Cut →
      M.mem l w ∧ M.mem j l ∧ ∃ s, M.SuccessorOf s j ∧ DyadicTailSmall_d pairs w g s l)
    (cover : ∀ p, M.mem p X → ∃ j, M.mem j n ∧ StageToken_d M F Cut n j p) :
    M.CardinalLessOrEqual pairs X P := by
  obtain_dep ⟨D,un⟩ := KP.exists_unionOfTwo kp n X
  obtainₛ H,hr,read := ⟪j,p ∈ D |
    j ∈ n ∧ p ∈ X ∧ stageToken_sat_l(F,Cut,n,j,p)⟫ using pairs
  obtain_dep ⟨D',un'⟩ := KP.exists_unionOfTwo kp n P
  obtainₛ K,kr,read' := ⟪j,B ∈ D' |
    j ∈ n ∧ B ∈ P ∧ j ∈ B ∧ ∀ i ∈ B, i ∉ j⟫ using pairs
  apply CantorMass.pieces Z (I := n) (H := H) (K := K)
  · intro p hp
    obtain_dep ⟨j,hj,hs⟩ := cover p hp
    exact ⟨j,hj,(read j p).mpr ⟨(un j).mpr (.inl hj),(un p).mpr (.inr hp),hj,hp,hs⟩⟩
  · intro i j B hi hj hB iB jB
    have hiB := ((read' i B).mp iB).2.2.2.2
    have hjB := ((read' j B).mp jB).2.2.2.2
    rcases ((hw.isOrdinal kp).mem hn).compare_eq_l Z.1 hi hj with eq | ij | ji
    · exact eq
    · exact (hjB.2 i hiB.1 ij).elim
    · exact (hiB.2 j hjB.1 ji).elim
  · intro j hj A Slice ha hs
    by_cases ne : ∃ p, M.mem p A
    · obtain_dep ⟨p,hp⟩ := ne
      obtain_dep ⟨g,l,jg,jl,ht,hnot⟩ := ((read j p).mp ((ha p).mp hp).2).2.2.2.2
      have jw := (hw.isOrdinal kp).transitive n hn j hj
      obtain_dep ⟨lw,jl',s,sj,tail⟩ := small j g l jw jg jl
      obtain_dep ⟨i,hi,r,a,B,q,ir,ar,bn,bi,aq,iq⟩ := ht
      have il : ¬ M.mem i l := fun h => hnot ⟨i,h,q,iq⟩
      have iw := (hw.isOrdinal kp).transitive n hn i hi
      have ln : M.MemberSubset l n := by
        rcases (hw.isOrdinal kp).compare_eq_l Z.1 lw iw with eq | li | il'
        · exact fun x hx => ((hw.isOrdinal kp).mem hn).transitive i hi x (eq ▸ hx)
        · exact fun x hx => ((hw.isOrdinal kp).mem hn).transitive i hi x
            (((hw.isOrdinal kp).mem iw).transitive l li x hx)
        · exact (il il').elim
      obtain_dep ⟨R,P',J,G,code,pow',pJ,prodG,hG⟩ := tail n hn ln
      have pe := Z.1.eq_of_same_members P P' (fun x => (pow x).trans (pow' x).symm)
      subst P'
      have Asub : M.MemberSubset A R := by
        intro x hx
        obtain_dep ⟨g',l',jg',jl',ht',hn'⟩ := ((read j x).mp ((ha x).mp hx).2).2.2.2.2
        have eg := ff.2 j g' g jg' jg
        have el := fc.2 j l' l jl' jl
        subst g'
        subst l'
        exact (code x).mpr ⟨ht',hn'⟩
      have slice B : M.mem B Slice ↔ M.mem B P ∧ M.mem j B ∧
          ∀ i, M.mem i B → ¬ M.mem i j := by
        constructor
        · intro h
          have h' := (read' j B).mp ((hs B).mp h).2
          exact ⟨((hs B).mp h).1,h'.2.2.2.2⟩
        · rintro ⟨hB,hjB,hfirst⟩
          exact (hs B).mpr ⟨hB,(read' j B).mpr ⟨(un' j).mpr (.inl hj),
            (un' B).mpr (.inr hB),hj,hB,hjB,hfirst⟩⟩
      exact CantorMass.trans Z (CantorMass.inc Z Asub)
        (small_mass_into_first_slice Z hw hn hj sj pow pJ prodG hG slice)
    · exact CantorMass.inc Z (fun x hx => (ne ⟨x,hx⟩).elim)

/-- The actual geometric union principle. Every noninitial rank is
assigned to a stage carrying that rank and a small-tail receipt beyond
its cutoff. -/
theoremₛ dyadic_geometric_union {w base f F Cut : M.Domain} (hw : M.IsOmega w)
    (initial : DyadicBudget_d pairs w base) (fn : M.IsSetFunctionFromTo pairs f w w)
    (ff : M.IsSetFunction pairs F) (fc : M.IsSetFunction pairs Cut)
    (small : ∀ j g l, M.mem j w → Entry_d M j g F → Entry_d M j l Cut →
      M.mem l w ∧ M.mem j l ∧ ∃ s, M.SuccessorOf s j ∧ DyadicTailSmall_d pairs w g s l)
    (assignment : ∀ i r, M.mem i w → Entry_d M i r f →
      Entry_d M i r base ∨ ∃ j g l, M.mem j w ∧ Entry_d M j g F ∧
        Entry_d M j l Cut ∧ Entry_d M i r g ∧ ¬ M.mem i l) :
    DyadicBudget_d pairs w f := by
  obtain_dep ⟨_,K,hK,bound⟩ := initial
  let o := hw.isOrdinal kp
  obtain_dep ⟨a,empty,ha⟩ := hw.1.1
  obtain_dep ⟨b,hb,hw_b⟩ := hw.1.2 a ha
  obtain_dep ⟨I,hI,hw_I⟩ := hw.1.2 b hw_b
  have aI : M.mem a I := (hI a).mpr (.inl hb.predecessor_mem)
  have bI : M.mem b I := hI.predecessor_mem
  have ne : a ≠ b := fun e => empty a (e.symm ▸ hb.predecessor_mem)
  obtain_dep ⟨L,hL,kL,al⟩ : ∃ L, M.mem L w ∧ M.MemberSubset K L ∧ M.mem a L := by
    rcases o.compare_eq_l Z.1 hK hw_b with eq | lt | gt
    · subst K
      exact ⟨b,hw_b,fun _ h => h,hb.predecessor_mem⟩
    · exact ⟨b,hw_b,(o.mem hw_b).transitive K lt,hb.predecessor_mem⟩
    · exact ⟨K,hK,fun _ h => h,(o.mem hK).transitive b gt a hb.predecessor_mem⟩
  obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs I L
  have finI : Finite_d pairs w I := ⟨I,hw_I,CantorMass.refl Z I⟩
  have finL : Finite_d pairs w L := ⟨L,hL,CantorMass.refl Z L⟩
  obtain_dep ⟨K',hK',dK⟩ := ZF.finite_product_l pairs zf hw finI finL prodD
  refine ⟨fn,K',hK',?_⟩
  intro n hn
  obtain_dep ⟨X0,P,H0,code0,pow,prod0,hsize⟩ := bound n hn
  obtain_dep ⟨X,code⟩ := dyadic_mass_exists Z hw fn hn
  obtainₛ Xs,cut := ⟪p ∈ X | ¬dyadicToken_sat_l(base,n,p)⟫
  have cov p (hp : M.mem p X) : M.mem p X0 ∨ M.mem p Xs :=
    (Classical.em (DyadicToken_d M base n p)).elim
      (fun h => .inl ((code0 p).mpr h))
      (fun h => .inr ((cut p).mpr ⟨hp,h⟩))
  have covs p (hp : M.mem p Xs) : ∃ j, M.mem j n ∧ StageToken_d M F Cut n j p := by
    obtain_dep ⟨i,hi,r,c,B,q,ir,cr,bn,bl,cq,iq⟩ := (code p).mp ((cut p).mp hp).1
    have iw := o.transitive n hn i hi
    rcases assignment i r iw ir with h0 | ⟨j,g,l,jw,jg,jl,gir,hli⟩
    · exact (((cut p).mp hp).2 ⟨i,hi,r,c,B,q,h0,cr,bn,bl,cq,iq⟩).elim
    · obtain ⟨lw,jl',_⟩ := small j g l jw jg jl
      have ji : M.mem j i := by
        rcases o.compare_eq_l Z.1 lw iw with e | li | il
        · exact e ▸ jl'
        · exact (o.mem iw).transitive l li j jl'
        · exact (hli il).elim
      have jn := (o.mem hn).transitive i hi j ji
      have notpre : ¬ PrefixToken_d M l p := by
        rintro ⟨i',il,q',pq⟩
        exact hli ((kpair_injective_l M iq pq).1.symm ▸ il)
      exact ⟨j,jn,g,l,jg,jl,⟨i,hi,r,c,B,q,gir,cr,bn,bl,cq,iq⟩,notpre⟩
  have hs := geometric_stage_cover Z hw hn pow ff fc small covs
  obtain_dep ⟨H,prodH⟩ := ZF.exists_cartesianProduct zf pairs L P
  have oldL := CantorMass.trans Z hsize (CantorMass.product Z prod0 prodH (CantorMass.inc Z kL) (CantorMass.refl Z P))
  have newL := CantorMass.trans Z hs (fixed_left_product_le Z al prodH)
  obtain_dep ⟨W,prodW⟩ := ZF.exists_cartesianProduct zf pairs I H
  have mid := two_cover_card Z aI bI ne cov oldL newL prodW
  obtain_dep ⟨V,prodV⟩ := ZF.exists_cartesianProduct zf pairs D P
  obtain_dep ⟨H',prodH'⟩ := ZF.exists_cartesianProduct zf pairs K' P
  have last := CantorMass.trans Z mid
    (CantorMass.trans Z (CantorMass.unassoc Z prodD prodV prodH prodW)
      (CantorMass.product Z prodV prodH' dK (CantorMass.refl Z P)))
  exact ⟨X,P,H',code,pow,prodH',last⟩

end Formalizations.MeetingMADNegativeInner

