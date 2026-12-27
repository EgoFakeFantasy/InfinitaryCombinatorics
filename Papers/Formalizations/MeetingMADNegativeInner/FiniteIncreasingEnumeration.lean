import Formalizations.MeetingMADNegativeInner.NativeDyadic
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- The INTERNAL finite ordinal size of a subset of ω is also its exact
membership order type. Invert the actual ordinal collapse to get the
canonical increasing bijection, valid even for nonstandard lengths. -/
theorem finite_subset_increasing_bijection {w k Q : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (sub : M.MemberSubset Q w)
    (size : M.Equinumerous pairs k Q) :
    ∃ F, M.IsSetBijectionFromTo pairs F k Q ∧
      ∀ i j x y, M.mem i j → Entry_d M i x F → Entry_d M j y F → M.mem x y := by
  obtain ⟨R,t,rel,well,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal zf pairs
    (hw.isOrdinal kp) sub
  have ot := type.isOrdinal zf pairs well
  have eq := size.trans zf pairs (type.equinumerous zf pairs well)
  have kt : k = t := by
    rcases KP.ordinal_trichotomy_l kp (hw.members_areOrdinals kp k hk) ot with e | h | h
    · exact e
    · obtain_dep ⟨s,succ,hs⟩ := hw.1.2 k hk
      have st : M.MemberSubset s t := fun i hi => ((succ i).mp hi).elim
        ((ot).transitive k h i) (fun e => (Z.1.eq_of_same_members i k e).symm ▸ h)
      obtain ⟨G,hG⟩ := (eq.symm zf pairs)
      obtain ⟨H,hH⟩ := ZF.exists_inclusionInjection zf pairs st
      exact (ZF.finite_ordinal_not_le_l pairs zf hw s hs k succ.predecessor_mem
        (ZF.exists_compositionInjection zf pairs hH hG.1)).elim
    · obtain ⟨F,hF⟩ := eq
      exact (ZF.finite_ordinal_not_le_l pairs zf hw k hk t h ⟨F,hF.1⟩).elim
  subst t
  obtain ⟨collapse,hCollapse,hRange⟩ := type
  have hFun : M.IsSetFunctionFromTo pairs collapse Q k := by
    refine ⟨hCollapse.1,hCollapse.2.1,fun x hx => ?_⟩
    obtain ⟨y,xy⟩ := (hCollapse.2.1 x).mp hx
    exact ⟨y,(hRange y).mpr ⟨x,xy⟩,xy⟩
  have hBij : M.IsSetBijectionFromTo pairs collapse Q k :=
    ⟨⟨hFun,hCollapse.isSetInjective zf pairs well⟩,fun y hy => by
      obtain ⟨x,xy⟩ := (hRange y).mp hy
      exact ⟨x,hFun.input_mem_of_pairMember xy,xy⟩⟩
  obtain ⟨F,bijection,inv⟩ := ZF.exists_inverseBijectionWithPairs zf pairs hBij
  exact ⟨F,bijection,fun i j x y ij ix jy =>
    ((rel x y).mp ((hCollapse.relation_iff_mem zf pairs well
      ((inv i x).mp ix) ((inv j y).mp jy)).mpr ij)).2.2⟩

/-- Canonical ordered enumeration is unique as an ACTUAL graph. This
identifies the image of any earlier ordered enumeration with the final
one once its order and bijectivity are preserved. -/
theorem finite_increasing_bijection_unique {w k Q F G : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (sub : M.MemberSubset Q w)
    (f : M.IsSetBijectionFromTo pairs F k Q) (g : M.IsSetBijectionFromTo pairs G k Q)
    (incF : ∀ i j x y, M.mem i j → Entry_d M i x F → Entry_d M j y F → M.mem x y)
    (incG : ∀ i j x y, M.mem i j → Entry_d M i x G → Entry_d M j y G → M.mem x y) : F = G := by
  classical
  obtainₛ D,hD := ⟪i ∈ k | ∃ x y, entry_sat_l(i,x,F) ∧ entry_sat_l(i,y,G) ∧ x ≠ y⟫
  have same i x y (ik : M.mem i k) (ix : Entry_d M i x F) (iy : Entry_d M i y G) : x = y := by
    apply Classical.byContradiction
    intro ne
    have iD := (hD i).mpr ⟨ik,x,y,ix,iy,ne⟩
    let ok := hw.members_areOrdinals kp k hk
    obtain ⟨j,jD,least⟩ := ok.wellOrder.least D (fun u hu => ((hD u).mp hu).1) ⟨i,iD⟩
    obtain ⟨jk,a,b,ja,jb,ab⟩ := (hD j).mp jD
    have earlier l c d (lj : M.mem l j) (lc : Entry_d M l c F) (ld : Entry_d M l d G) : c = d := by
      apply Classical.byContradiction
      intro cd
      have lD := (hD l).mpr ⟨ok.transitive j jk l lj,c,d,lc,ld,cd⟩
      rcases least l lD with eq | jl
      · exact KP.mem_irrefl_d kp j ((Z.1.eq_of_same_members j l eq).symm ▸ lj)
      · exact KP.mem_irrefl_d kp j ((ok.mem jk).transitive l lj j jl)
    have aw := sub a (f.1.1.output_mem_of_pairMember ja)
    have bw := sub b (g.1.1.output_mem_of_pairMember jb)
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 aw bw with eq | a'b | b'a
    · exact ab eq
    · obtain ⟨l,lk,la⟩ := g.2 a (f.1.1.output_mem_of_pairMember ja)
      have lj : M.mem l j := by
        rcases ok.compare_eq_l Z.1 lk jk with eq | h | h
        · exact (ab (g.1.1.1.2 j a b (eq ▸ la) jb)).elim
        · exact h
        · exact (KP.mem_irrefl_d kp a
            (((hw.isOrdinal kp).mem aw).transitive b (incG j l b a h jb la) a a'b)).elim
      obtain ⟨c,cQ,lc⟩ := f.1.1.2.2 l lk
      have ca := earlier l c a lj lc la
      subst c
      exact KP.mem_irrefl_d kp j (f.1.2 l j a lc ja ▸ lj)
    · obtain ⟨l,lk,lb⟩ := f.2 b (g.1.1.output_mem_of_pairMember jb)
      have lj : M.mem l j := by
        rcases ok.compare_eq_l Z.1 lk jk with eq | h | h
        · exact (ab ((f.1.1.1.2 j b a (eq ▸ lb) ja).symm)).elim
        · exact h
        · exact (KP.mem_irrefl_d kp b
            (((hw.isOrdinal kp).mem bw).transitive a (incF j l a b h ja lb) b b'a)).elim
      obtain ⟨d,dQ,ld⟩ := g.1.1.2.2 l lk
      have bd := earlier l b d lj lb ld
      subst d
      exact KP.mem_irrefl_d kp j (g.1.2 l j b ld jb ▸ lj)
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro hp
    obtain ⟨i,x,px⟩ := f.1.1.1.1 p hp
    have ix : Entry_d M i x F := ⟨p,px,hp⟩
    have ik := f.1.1.input_mem_of_pairMember ix
    obtain ⟨y,_,iy⟩ := g.1.1.2.2 i ik
    have e := same i x y ik ix iy
    subst y
    obtain ⟨q,qx,hq⟩ := iy
    exact (kpair_unique_l M Z.1 qx px) ▸ hq
  · intro hp
    obtain ⟨i,y,py⟩ := g.1.1.1.1 p hp
    have iy : Entry_d M i y G := ⟨p,py,hp⟩
    have ik := g.1.1.input_mem_of_pairMember iy
    obtain ⟨x,_,ix⟩ := f.1.1.2.2 i ik
    have e := same i x y ik ix iy
    subst y
    obtain ⟨q,qx,hq⟩ := ix
    exact (kpair_unique_l M Z.1 qx py) ▸ hq

end Formalizations.MeetingMADNegativeInner
