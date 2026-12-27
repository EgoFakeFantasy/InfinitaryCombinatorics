import Formalizations.MeetingMADNegativeInner.RichIndexedMenu
import Formalizations.MeetingMADNegativeInner.SlalomFinite
import Formalizations.MeetingMADNegativeInner.FiniteIncreasingEnumeration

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate OrderedRowEnum_d / orderedRowEnum_m (d p e) in M using I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(e,d,p) ∧
    ∀ i j x y, i ∈ j → entry_sat_l(i,x,e) → entry_sat_l(j,y,e) → x ∈ y⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MenuMaskGood_d / menuMaskGood_m (w k r h d F S Menus p C) in M using I :=
  ⟪C ⊆ d ∧ Formula.satisfies_cardinalLessOrEqual_iff(C,h) ∧
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(d,C) ∧
    ∃ Q ∈ S, Q ⊆ w ∧ p ⊆ Q ∧
      (∀ x ∈ Q, x ∈ p ∨ ∃ a ∈ F, x ∈ a) ∧
      ∃ e f, orderedRowEnum_sat_l(d,p,e) ∧ orderedRowEnum_sat_l(k,Q,f) ∧
        ∀ B ∈ Menus, ¬ localSplit_sat_l(B,r,h) →
          ∃ i ∈ C, ∃ j ∈ B, ∃ x, entry_sat_l(i,x,e) ∧ entry_sat_l(j,x,f)⟫

/-- Encode a positional mask on one genuine raw lift. -/
theoremₛ menu_mask_exists {w k r h d F S Menus T p Q : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k) (hd : M.mem d w)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (eqd : M.Equinumerous pairs d T) (hp : M.Equinumerous pairs T p)
    (pw : M.MemberSubset p w) (hQS : M.mem Q S) (qw : M.MemberSubset Q w)
    (hQ : M.Equinumerous pairs k Q) (pq : M.MemberSubset p Q)
    (bound : ∀ x, M.mem x Q → M.mem x p ∨ ∃ a, M.mem a F ∧ M.mem x a)
    (width : M.CardinalLessOrEqual pairs Menus h)
    (sub : ∀ B, M.mem B Menus → M.MemberSubset B k) :
    ∃ C, MenuMaskGood_d pairs w k r h d F S Menus p C := by
  have eqp := eqd.trans zf pairs hp
  obtain_dep ⟨e,eb,ei⟩ := finite_subset_increasing_bijection Z hw hd pw eqp
  obtain_dep ⟨f,fb,fi⟩ := finite_subset_increasing_bijection Z hw hk qw hQ
  obtain_dep ⟨D,dp,dh,proper,hit⟩ := select_indexed_anchors Z hw hk hr hT hp hQ pq fb width sub
  obtain_dep ⟨g,gb,inv⟩ := ZF.exists_inverseBijectionWithPairs zf pairs eb
  obtain_dep ⟨C,claw,dc⟩ := image_subset_bijection Z gb dp
  have cd : M.MemberSubset C d := fun i hi => ((claw i).mp hi).1
  obtain_dep ⟨a,ab⟩ := dc
  obtain_dep ⟨b,bb⟩ := (show M.Equinumerous pairs D C from ⟨a,ab⟩).symm zf pairs
  have ch := CantorMass.trans Z ⟨b,bb.1⟩ dh
  have cproper : ¬ M.CardinalLessOrEqual pairs d C := by
    intro c
    exact proper (CantorMass.trans Z ⟨g,gb.1⟩ (CantorMass.trans Z c ⟨b,bb.1⟩))
  refine ⟨C,cd,ch,cproper,Q,hQS,qw,pq,bound,e,f,⟨eb,ei⟩,⟨fb,fi⟩,?_⟩
  intro B bm nh
  obtain_dep ⟨x,xd,j,jb,jx⟩ := hit B bm nh
  obtain_dep ⟨i,id,xi⟩ := gb.1.1.2.2 x (dp x xd)
  exact ⟨i,(claw i).mpr ⟨id,x,xd,xi⟩,j,jb,x,(inv x i).mp xi,jx⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MenuMaskCode_d / menuMaskCode_m (w k r h d F S Menus L p v) in M using I :=
  ⟪∃ C, entry_sat_l(v,C,L) ∧ menuMaskGood_sat_l(w,k,r,h,d,F,S,Menus,p,C)⟫

/-- One actual selective carrier and one proper POSITIONAL mask work
for every raw subset of the original arity. The lift in the conclusion
is an original row packet, and its ordered index map is explicit. -/
theoremₛ homogeneous_indexed_menu_mask {w A U k r h S Menus : M.Domain}
    (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (rich : RichAt_d pairs w A U k r S)
    (width : M.CardinalLessOrEqual pairs Menus h)
    (sub : ∀ B, M.mem B Menus → M.MemberSubset B k) :
    ∃ T Y F d C, RichData pairs w A U k r S T Y F ∧ M.mem d w ∧ M.Equinumerous pairs d T ∧
      M.MemberSubset C d ∧ M.CardinalLessOrEqual pairs C h ∧
      ¬ M.CardinalLessOrEqual pairs d C ∧
      ∀ p, M.MemberSubset p Y → M.Equinumerous pairs d p →
        MenuMaskGood_d pairs w k r h d F S Menus p C := by
  obtain_dep ⟨T,Y,F,b⟩ := (richAt_data Z).mp rich
  have tf : Finite_d pairs w T := ⟨k,b.hk,CantorMass.inc Z (fun x hx => ((b.tail x).mp hx).1)⟩
  obtain_dep ⟨d,hd,eqd⟩ := finite_ordinal_rep Z hw tf
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf d
  have df : Finite_d pairs w d := ⟨d,hd,CantorMass.inc Z (fun _ h => h)⟩
  have pf := ZF.finite_power_l zf pairs hw df pow
  obtain_dep ⟨K,hK,L,lb⟩ := finite_ordinal_rep Z hw pf
  have kf : Finite_d pairs w K := ⟨K,hK,CantorMass.inc Z (fun _ h => h)⟩
  have kw : M.MemberSubset K w := fun x hx => (hw.isOrdinal kp).transitive K hK x hx
  obtainₛ R,rlaw := ⟪p ∈ 𝒫(w) | p ⊆ Y ∧ Formula.satisfies_equinumerous_iff(d,p)⟫ using pairs
  let ρ := (((((((((Definable.nilEnv w).push w).push k).push r).push h).push d).push F).push S).push Menus).push L
  let φ : BinarySchema 9 := {code := closedₛ menuMaskCode_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read p v : φ.denote ρ p v ↔ MenuMaskCode_d pairs w k r h d F S Menus L p v :=
    readₛ menuMaskCode_sat_l pairs Z.1 ((ρ.push p).push v)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,gf,gLaw⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := R) (Y := K) (by
    intro p pR
    obtain ⟨pw,py,ep⟩ := (rlaw p).mp pR
    have hp := (eqd.symm zf pairs).trans zf pairs ep
    obtain_dep ⟨Q,QS,qw,qeq,pq,bound⟩ := b.lift p py hp
    obtain_dep ⟨C,good⟩ := menu_mask_exists Z hw b.hk b.hr hd b.tail eqd hp pw QS qw qeq pq bound width sub
    obtain_dep ⟨v,vK,vC⟩ := lb.2 C ((pow C).mpr good.1)
    exact ⟨v,vK,(read p v).mpr ⟨C,vC,good⟩⟩)
  obtain_dep ⟨V,VU,VY,v,vw,hom⟩ := selective_finite_alphabet Z hw uf ram df K kf kw Y b.large G (by
    intro p py ep
    exact gf.2.2 p ((rlaw p).mpr ⟨fun x hx => b.ynat x (py x hx),py,ep⟩))
  have infV : ¬ M.CardinalLessOrEqual pairs V d := fun he => free V VU ⟨d,hd,he⟩
  have Vw : M.MemberSubset V w := fun x hx => b.ynat x (VY x hx)
  obtain_dep ⟨p,pV,ep⟩ := bl_ordinal_packet_l pairs zf (hw.isOrdinal kp) ((hw.isOrdinal kp).mem hd) Vw infV
  have pv := hom p pV ep
  obtain_dep ⟨C,vC,good⟩ := (read p v).mp (gLaw p v pv)
  refine ⟨T,V,F,d,C,?_,hd,eqd,good.1,good.2.1,good.2.2.1,?_⟩
  · exact ⟨b.hk,b.hr,b.tail,VU,Vw,b.old,b.finite,
      fun x hx a ha => b.disjoint x (VY x hx) a ha,
      fun q hq he => b.lift q (fun x hx => VY x (hq x hx)) he⟩
  · intro q qV eq
    obtain_dep ⟨C',vC',good'⟩ := (read q v).mp (gLaw q v (hom q qV eq))
    exact (lb.1.1.1.2 v C' C vC' vC) ▸ good'

#print axioms homogeneous_indexed_menu_mask
end Formalizations.MeetingMADNegativeInner

