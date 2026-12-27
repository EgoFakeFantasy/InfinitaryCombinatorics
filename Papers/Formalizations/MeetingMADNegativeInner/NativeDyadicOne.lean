import Formalizations.MeetingMADNegativeInner.NativeDyadic
import MassCancel

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- Two actual cardinal bounds into a common set give a tagged bound on
any covered set. The source pieces need not be disjoint. -/
theoremₛ two_cover_card {A B C H I X a b : M.Domain}
    (ha : M.mem a I) (hb : M.mem b I) (ne : a ≠ b)
    (cover : ∀ x, M.mem x C → M.mem x A ∨ M.mem x B)
    (ac : M.CardinalLessOrEqual pairs A H) (bc : M.CardinalLessOrEqual pairs B H)
    (prod : M.IsCartesianProduct pairs X I H) : M.CardinalLessOrEqual pairs C X := by
  obtain_dep ⟨f,hf⟩ := ac
  obtain_dep ⟨g,hg⟩ := bc
  obtainₛ k,fk,edge := ⟪x ∈ C ↦ v ∈ X |
      (x ∈ A ∧ ∃ y, entry_sat_l(x,y,f) ∧ kpair_sat_l(v,a,y)) ∨
      (x ∉ A ∧ ∃ y, entry_sat_l(x,y,g) ∧ kpair_sat_l(v,b,y))⟫ using pairs
  case total =>
    intro x hx
    by_cases h : M.mem x A
    · obtain_dep ⟨y,_,xy⟩ := hf.1.2.2 x h
      obtain_dep ⟨v,hv⟩ := (pairs).total a y
      exact ⟨v,.inl ⟨h,y,xy,hv⟩⟩
    · obtain_dep ⟨y,_,xy⟩ := hg.1.2.2 x ((cover x hx).resolve_left h)
      obtain_dep ⟨v,hv⟩ := (pairs).total b y
      exact ⟨v,.inr ⟨h,y,xy,hv⟩⟩
  case unique =>
    intro x _ u v hu hv
    rcases hu with ⟨h,y,xy,p⟩ | ⟨h,y,xy,p⟩ <;>
      rcases hv with ⟨l,z,xz,q⟩ | ⟨l,z,xz,q⟩
    · have e := hf.1.1.2 x y z xy xz
      subst z
      exact kpair_unique_l M Z.1 p q
    · exact (l h).elim
    · exact (h l).elim
    · have e := hg.1.1.2 x y z xy xz
      subst z
      exact kpair_unique_l M Z.1 p q
  case bound =>
    rintro x v _ (⟨_,y,xy,p⟩ | ⟨_,y,xy,p⟩)
    · exact (prod v).mpr ⟨a,ha,y,hf.1.output_mem_of_pairMember xy,p⟩
    · exact (prod v).mpr ⟨b,hb,y,hg.1.output_mem_of_pairMember xy,p⟩
  refine ⟨k,fk,?_⟩
  intro x y v xv yv
  rcases ((edge x v).mp xv).2 with ⟨_,i,xi,p⟩ | ⟨_,i,xi,p⟩ <;>
    rcases ((edge y v).mp yv).2 with ⟨_,j,yj,q⟩ | ⟨_,j,yj,q⟩
  · have e := (kpair_injective_l M p q).2
    subst j
    exact hf.2 x y i xi yj
  · exact (ne (kpair_injective_l M p q).1).elim
  · exact (ne (kpair_injective_l M p q).1.symm).elim
  · have e := (kpair_injective_l M p q).2
    subst j
    exact hg.2 x y i xi yj

/-- The changed-coordinate tokens inject into the new rank times the
unchanged denominator powerset: retain their actual inner ordered pair. -/
theoremₛ dyadic_changed_tokens_le {w f n X P j r A H : M.Domain}
    (fn : M.IsSetFunctionFromTo pairs f w w)
    (code : DyadicMassCode_d M f n X) (pow : M.IsPowerSetOf P n)
    (jr : Entry_d M j r f)
    (cut : ∀ p, M.mem p A ↔ M.mem p X ∧ ∃ q, KPair_d M p j q)
    (prod : M.IsCartesianProduct pairs H r P) : M.CardinalLessOrEqual pairs A H := by
  obtainₛ g,fg,read := ⟪p ∈ A ↦ q ∈ H | kpair_sat_l(p,j,q)⟫ using pairs
  case unique =>
    intro p _ x y px py
    exact (kpair_injective_l M px py).2
  case bound =>
    intro p q hp pq
    obtain_dep ⟨i,hi,r',a,B,q',ir,ar,bn,_,aq,iq⟩ := (code p).mp ((cut p).mp hp).1
    obtain ⟨ie,qe⟩ := kpair_injective_l M iq pq
    subst i
    subst q'
    have re := fn.1.2 j r' r ir jr
    subst r'
    exact (prod q).mpr ⟨a,ar,B,(pow B).mpr bn,aq⟩
  refine ⟨g,fg,?_⟩
  intro p p' q pq p'q
  exact kpair_unique_l M Z.1 ((read p q).mp pq).2 ((read p' q).mp p'q).2

/-- A literal change of one internal coordinate, by any internal finite
rank, preserves bounded dyadic mass. This is a boundedness statement
sufficient for one graft, not a quantitative countable fusion theorem. -/
theoremₛ dyadic_one_coordinate {w f f' j r' : M.Domain} (hw : M.IsOmega w)
    (old : DyadicBudget_d pairs w f)
    (fn' : M.IsSetFunctionFromTo pairs f' w w)
    (jr' : Entry_d M j r' f')
    (same : ∀ i, M.mem i w → i ≠ j → ∀ r, Entry_d M i r f' → Entry_d M i r f) :
    DyadicBudget_d pairs w f' := by
  obtain_dep ⟨fn,K,hK,bound⟩ := old
  have hrw := fn'.output_mem_of_pairMember jr'
  let o := hw.isOrdinal kp
  obtain_dep ⟨L,hL,kL,rL⟩ : ∃ L, M.mem L w ∧
      M.MemberSubset K L ∧ M.MemberSubset r' L := by
    rcases o.compare_eq_l Z.1 hK hrw with eq | lt | gt
    · subst r'
      exact ⟨K,hK,fun _ h => h,fun _ h => h⟩
    · exact ⟨r',hrw,(o.mem hrw).transitive K lt,fun _ h => h⟩
    · exact ⟨K,hK,fun _ h => h,(o.mem hK).transitive r' gt⟩
  obtain_dep ⟨a,empty,ha⟩ := hw.1.1
  obtain_dep ⟨b,hb,hw_b⟩ := hw.1.2 a ha
  obtain_dep ⟨I,hI,hw_I⟩ := hw.1.2 b hw_b
  have aI : M.mem a I := (hI a).mpr (.inl hb.predecessor_mem)
  have bI : M.mem b I := hI.predecessor_mem
  have ne : a ≠ b := fun e => empty a (e.symm ▸ hb.predecessor_mem)
  obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs I L
  have finI : Finite_d pairs w I := ⟨I,hw_I,CantorMass.refl Z I⟩
  have finL : Finite_d pairs w L := ⟨L,hL,CantorMass.refl Z L⟩
  obtain_dep ⟨K',hK',dK⟩ := ZF.finite_product_l pairs zf hw finI finL prodD
  refine ⟨fn',K',hK',?_⟩
  intro n hn
  obtain_dep ⟨X,P,H,code,pow,prod,hsize⟩ := bound n hn
  obtain_dep ⟨X',code'⟩ := dyadic_mass_exists Z hw fn' hn
  obtainₛ A,cut := ⟪p ∈ X' | ∃ q, kpair_sat_l(p,j,q)⟫
  have cover p (hp : M.mem p X') : M.mem p X ∨ M.mem p A := by
    obtain_dep ⟨i,hi,r,c,B,q,ir,cr,bn,bl,cq,iq⟩ := (code' p).mp hp
    by_cases e : i = j
    · exact Or.inr ((cut p).mpr ⟨hp,q,e ▸ iq⟩)
    · have iw := o.transitive n hn i hi
      exact Or.inl ((code p).mpr ⟨i,hi,r,c,B,q,same i iw e r ir,cr,bn,bl,cq,iq⟩)
  obtain_dep ⟨Hc,prodC⟩ := ZF.exists_cartesianProduct zf pairs r' P
  have hc := dyadic_changed_tokens_le Z fn' code' pow jr' cut prodC
  obtain_dep ⟨H0,prod0⟩ := ZF.exists_cartesianProduct zf pairs L P
  have old0 : M.CardinalLessOrEqual pairs X H0 :=
    CantorMass.trans Z hsize (CantorMass.product Z prod prod0 (CantorMass.inc Z kL) (CantorMass.refl Z P))
  have new0 : M.CardinalLessOrEqual pairs A H0 :=
    CantorMass.trans Z hc (CantorMass.product Z prodC prod0 (CantorMass.inc Z rL) (CantorMass.refl Z P))
  obtain_dep ⟨W,prodW⟩ := ZF.exists_cartesianProduct zf pairs I H0
  have mid := two_cover_card Z aI bI ne cover old0 new0 prodW
  obtain_dep ⟨V,prodV⟩ := ZF.exists_cartesianProduct zf pairs D P
  obtain_dep ⟨H',prodH'⟩ := ZF.exists_cartesianProduct zf pairs K' P
  have last : M.CardinalLessOrEqual pairs X' H' := CantorMass.trans Z mid
    (CantorMass.trans Z (CantorMass.unassoc Z prodD prodV prod0 prodW)
      (CantorMass.product Z prodV prodH' dK (CantorMass.refl Z P)))
  exact ⟨X',P,H',code',pow,prodH',last⟩

end Formalizations.MeetingMADNegativeInner

