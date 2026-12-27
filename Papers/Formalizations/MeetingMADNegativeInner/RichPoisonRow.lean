import Formalizations.MeetingMADNegativeInner.RichCommonAnchors
import Formalizations.MeetingMADNegativeInner.NativePacketCompletion
import YesMetaZFC.SetTheory.Filter.Extension

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MenuMaskCarrier_d / menuMaskCarrier_m (w A U k r h S Menus Y) in M using I :=
  ⟪Y ∈ U ∧ Y ⊆ w ∧ ∃ T F d C,
    (∀ x, x ∈ T ↔ x ∈ k ∧ x ∉ r) ∧
    F ⊆ A ∧ finite_sat_l(w,F) ∧ (∀ x ∈ Y, ∀ a ∈ F, x ∉ a) ∧
    d ∈ w ∧ Formula.satisfies_equinumerous_iff(d,T) ∧ C ⊆ d ∧
    Formula.satisfies_cardinalLessOrEqual_iff(C,h) ∧
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(d,C) ∧
    ∀ p, p ⊆ Y → Formula.satisfies_equinumerous_iff(d,p) →
      menuMaskGood_sat_l(w,k,r,h,d,F,S,Menus,p,C)⟫

theoremₛ menu_mask_carrier_exists {w A U k r h S Menus : M.Domain}
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (ram : RawHomFinite_d pairs w U)
    (rich : RichAt_d pairs w A U k r S)
    (width : M.CardinalLessOrEqual pairs Menus h)
    (sub : ∀ B, M.mem B Menus → M.MemberSubset B k) :
    ∃ Y, MenuMaskCarrier_d pairs w A U k r h S Menus Y := by
  obtain_dep ⟨T,Y,F,d,C,b,hd,eq,cd,ch,proper,hom⟩ :=
    homogeneous_indexed_menu_mask Z hw sel.free.ultra sel.free.infinite ram rich width sub
  exact ⟨Y,b.large,b.ynat,T,F,d,C,b.tail,b.old,b.finite,b.disjoint,hd,eq,cd,ch,proper,hom⟩

/-- A native free ultrafilter is closed under actual natural tails. -/
theoremₛ native_free_tail {w A U J l : M.Domain}
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (hJ : M.mem J U) (hl : M.mem l w) :
    ∃ V, M.mem V U ∧ ∀ x, M.mem x V ↔ M.mem x J ∧ M.mem l x := by
  obtain_dep ⟨s,succ,sw⟩ := hw.1.2 l hl
  obtainₛ L,lLaw := ⟪x ∈ w | x ∉ s⟫
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf w
  have ssub : M.MemberSubset s w := fun x hx => (hw.isOrdinal kp).transitive s sw x hx
  have lU : M.mem L U := (FilterZF.maximal_decides_d kp pow sel.free.ultra ssub lLaw).resolve_left
    (fun h => sel.free.infinite s h ⟨s,sw,CantorMass.inc Z (fun _ h => h)⟩)
  obtain_dep ⟨W,WU,wJ,wL⟩ := sel.free.ultra.1.2.2.2 J L hJ lU
  obtainₛ V,vLaw := ⟪x ∈ J | l ∈ x⟫
  have vw : M.MemberSubset V w := fun x hx => sel.free.ultra.1.1 J hJ x ((vLaw x).mp hx).1
  have WV : M.MemberSubset W V := by
    intro x hx
    have h := (lLaw x).mp (wL x hx)
    have lx : M.mem l x := by
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 hl h.1 with e | lt | gt
      · exact (h.2 (e ▸ succ.predecessor_mem)).elim
      · exact lt
      · exact (h.2 ((succ x).mpr (.inl gt))).elim
    exact (vLaw x).mpr ⟨wJ x hx,lx⟩
  exact ⟨V,sel.free.ultra.1.2.2.1 W V WU WV vw,vLaw⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate IndexedPoisonHit_d / indexedPoisonHit_m (k Q B a i) in M using I :=
  ⟪∃ f, orderedRowEnum_sat_l(k,Q,f) ∧
    ∃ j ∈ B, ∃ x ∈ a, i ∈ x ∧ entry_sat_l(j,x,f)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate IndexedPoisonRow_d / indexedPoisonRow_m (w A U k r h i S Menus a R) in M using I :=
  ⟪R ⊆ S ∧ packetRow_sat_l(w,k,R) ∧
    (∃ r', minRich_sat_l(w,A,U,k,r',R) ∧ r ⊆ r' ∧ localSplit_sat_l(r',r,h)) ∧
    ∀ Q ∈ R, ∀ B ∈ Menus, ¬localSplit_sat_l(B,r,h) → indexedPoisonHit_sat_l(k,Q,B,a,i)⟫

/-- Literal local poison for every high menu using a common old actor
chosen from the shared carrier. Internal ranks and positions are exact. -/
theoremₛ native_poison_mask_row {w A U k r h i S Menus Y H a C0 J : M.Domain}
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (iw : M.mem i w) (old : MinRich_d pairs w A U k r S)
    (row : PacketRow_d pairs w k S)
    (carrier : MenuMaskCarrier_d pairs w A U k r h S Menus Y)
    (tail : TailSub_d M w H Y) (oldA : M.mem a A)
    (inf : InfiniteReal_d M w C0) (JU : M.mem J U)
    (cLaw : ∀ x, M.mem x C0 ↔ M.mem x H ∧ M.mem x a)
    (jLaw : ∀ x, M.mem x J → M.mem x H ∧ ¬ M.mem x a)
    (spacing : ∀ m, M.mem m w → ∀ lo, M.mem lo w → ∃ c, M.mem c w ∧
      (∀ x, M.mem x J → M.mem c x → GapRoom_d pairs C0 m lo x) ∧
      (∀ x y, M.mem x J → M.mem y J → M.mem c x → M.mem x y →
        GapRoom_d pairs C0 m x y)) :
    ∃ R, IndexedPoisonRow_d pairs w A U k r h i S Menus a R := by
  have ko := (hw.isOrdinal kp).mem old.1.1
  have hr := old.1.2.1
  have hk := old.1.1
  obtain_dep ⟨YU,Yw,T,F,d,C,tLaw,FA,Ffin,dis,hd,dT,cd,ch,proper,hom⟩ := carrier
  have cf : Finite_d pairs w C := ⟨d,hd,CantorMass.inc Z cd⟩
  obtain_dep ⟨m,hm,mC⟩ := finite_ordinal_rep Z hw cf
  obtain_dep ⟨f,fb⟩ := dT
  have tsmall : ¬ M.CardinalLessOrEqual pairs T C := fun h =>
    proper (CantorMass.trans Z ⟨f,fb.1⟩ h)
  obtain_dep ⟨s,hs,rs,E,eLaw,ec⟩ := anchor_rank_from_small Z hw hk hr tLaw cf tsmall
  obtainₛ T',t'Law := ⟪x ∈ k | x ∉ s⟫
  obtainₛ D,dLaw := ⟪x ∈ d | x ∉ C⟫
  have rem := mask_remaining_size Z hw hk hr tLaw ⟨f,fb⟩ cd hs rs eLaw ec dLaw t'Law
  obtain_dep ⟨t,tw,tfit⟩ := tail
  have choose_max {a b : M.Domain} (aw : M.mem a w) (bw : M.mem b w) :
      ∃ l, M.mem l w ∧ (a=l ∨ M.mem a l) ∧ (b=l ∨ M.mem b l) := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 aw bw with eq | lt | gt
    · exact ⟨b,bw,.inl eq,.inl rfl⟩
    · exact ⟨b,bw,.inr lt,.inl rfl⟩
    · exact ⟨a,aw,.inl rfl,.inr gt⟩
  have below {u l x : M.Domain} (xw : M.mem x w) (lx : M.mem l x)
      (ul : u=l ∨ M.mem u l) : M.mem u x :=
    ul.elim (fun e => e.symm ▸ lx) (fun h => ((hw.isOrdinal kp).mem xw).transitive l lx u h)
  obtain_dep ⟨lo,lw,tl,il⟩ := choose_max tw iw
  obtain_dep ⟨c,cw,first,between⟩ := spacing m hm lo lw
  obtain_dep ⟨l,l'w,cl,ll⟩ := choose_max cw lw
  obtain_dep ⟨V,VU,vLaw⟩ := native_free_tail Z hw sel JU l'w
  have Vw : M.MemberSubset V w := sel.free.ultra.1.1 V VU
  have VY : M.MemberSubset V Y := fun x hx => tfit x
    (jLaw x ((vLaw x).mp hx).1).1 (below (Vw x hx)
      (below (Vw x hx) ((vLaw x).mp hx).2 ll) tl)
  have Vlo x (hx : M.mem x V) : M.mem lo x :=
    below (Vw x hx) ((vLaw x).mp hx).2 ll
  have Vc x (hx : M.mem x V) : M.mem c x :=
    below (Vw x hx) ((vLaw x).mp hx).2 cl
  obtainₛ F',fLaw := ⟪F ∪ {a}⟫
  have f'law x : M.mem x F' ↔ M.mem x F ∨ x=a := by
    simpa using fLaw x
  have f'A : M.MemberSubset F' A := fun x hx => ((f'law x).mp hx).elim (FA x)
    (fun e => e.symm ▸ oldA)
  have f'fin := ZF.finite_insert_l pairs zf hw Ffin f'law
  obtainₛ R,rLaw := ⟪Q ∈ S | ∀ B ∈ Menus,
    ¬localSplit_sat_l(B,r,h) → indexedPoisonHit_sat_l(k,Q,B,a,i)⟫ using pairs
  have sub : M.MemberSubset R S := fun Q hQ => ((rLaw Q).mp hQ).1
  have rich : RichAt_d pairs w A U k s R := by
    refine ⟨hk,hs,T',t'Law,V,VU,Vw,F',f'A,f'fin,?_,?_⟩
    · intro x hx b hb xb
      rcases (f'law b).mp hb with bf | eq
      · exact dis x (VY x hx) b bf xb
      · exact (jLaw x ((vLaw x).mp hx).1).2 (eq ▸ xb)
    · intro P PV tP
      have Pw : M.MemberSubset P w := fun x hx => Vw x (PV x hx)
      have eq : M.Equinumerous pairs D P := rem.trans zf pairs tP
      obtain_dep ⟨p,g,gg,Pp,pFit,gFit⟩ := native_packet_completion Z hw hd lw cd Pw hm mC
        ⟨D,dLaw,eq⟩ (fun x hx => Vlo x (PV x hx)) inf
        (fun x hx => first x ((vLaw x).mp (PV x hx)).1 (Vc x (PV x hx)))
        (fun x y hx hy xy => between x y ((vLaw x).mp (PV x hx)).1 ((vLaw y).mp (PV y hy)).1
          (Vc x (PV x hx)) xy)
      have pY : M.MemberSubset p Y := by
        intro x hx
        obtain ⟨fit,lx⟩ := pFit x hx
        rcases fit with hP | hc
        · exact VY x (PV x hP)
        · exact tfit x ((cLaw x).mp hc).1 (below (inf.1 x hc) lx tl)
      have size : M.Equinumerous pairs d p := ⟨g,gg.1⟩
      obtain_dep ⟨_,_,_,Q,QS,Qw,pQ,Qbound,e,u,ee,uu,hit⟩ := hom p pY size
      have ge := finite_increasing_bijection_unique Z hw hd (fun x hx => Yw x (pY x hx))
        gg.1 ee.1 gg.2 ee.2
      subst e
      have all B (bm : M.mem B Menus) (high : ¬LocalSplit_d pairs B r h) :
          IndexedPoisonHit_d pairs k Q B a i := by
        obtain_dep ⟨j,jC,b,bB,x,jx,bx⟩ := hit B bm high
        obtain ⟨xc,xl⟩ := (gFit j x jx).1 jC
        exact ⟨u,uu,b,bB,x,((cLaw x).mp xc).2,below (inf.1 x xc) xl il,bx⟩
      refine ⟨Q,(rLaw Q).mpr ⟨QS,all⟩,Qw,⟨u,uu.1⟩,fun x hx => pQ x (Pp x hx),?_⟩
      intro x hx
      rcases Qbound x hx with hp | ⟨b,bF,xb⟩
      · rcases (pFit x hp).1 with hP | xc
        · exact .inl hP
        · exact .inr ⟨a,(f'law a).mpr (.inr rfl),((cLaw x).mp xc).2⟩
      · exact .inr ⟨b,(f'law b).mpr (.inl bF),xb⟩
  obtain_dep ⟨r',minR⟩ := exists_minRich Z hw ⟨s,rich⟩
  have r'k := minR.1.2.1
  have rr' : M.MemberSubset r r' := by
    rcases ko.compare_eq_l Z.1 hr r'k with e | lt | gt
    · exact e ▸ (fun _ h => h)
    · exact (ko.mem r'k).transitive r lt
    · exact (old.2 r' gt (richAt_mono Z minR.1 sub)).elim
  have r's : M.MemberSubset r' s := by
    rcases ko.compare_eq_l Z.1 r'k hs with e | lt | gt
    · exact e ▸ (fun _ h => h)
    · exact (ko.mem hs).transitive r' lt
    · exact (minR.2 s gt rich).elim
  exact ⟨R,sub,⟨row.1,fun Q hQ => row.2 Q (sub Q hQ)⟩,
    ⟨r',minR,rr',raised_rank_split Z hw hk r'k hs rr' r's eLaw ec ch⟩,
    fun Q hQ => ((rLaw Q).mp hQ).2⟩

#print axioms native_poison_mask_row
end Formalizations.MeetingMADNegativeInner
