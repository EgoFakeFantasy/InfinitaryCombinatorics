import Formalizations.MeetingMADNegativeInner.NativeReciprocalPieces
import HullFinite

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- Every internally finite set of grid points is contained in some
internally finite prefix of rows. -/
theoremₛ finite_grid_row_bound {w K W Y : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (fin : Finite_d pairs w Y) (sub : M.MemberSubset Y W) :
    ∃ n, M.mem n w ∧ ∀ p, M.mem p Y → ∃ i, M.mem i n ∧ ∃ a, KPair_d M p i a := by
  obtainₛ F,fn,law := ⟪p ∈ Y ↦ i ∈ w | ∃ a, kpair_sat_l(p,i,a)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨i,iw,k,a,ik,ak,pa⟩ := (grid.2.2 p).mp (sub p hp)
    exact ⟨i,a,pa⟩
  case unique =>
    rintro p _ i j ⟨a,pa⟩ ⟨b,pb⟩
    exact (kpair_injective_l M pa pb).1
  case bound =>
    rintro p i hp ⟨a,pa⟩
    obtain_dep ⟨j,jw,k,b,jk,bk,pb⟩ := (grid.2.2 p).mp (sub p hp)
    exact (kpair_injective_l M pb pa).1 ▸ jw
  obtain_dep ⟨E,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have fe : M.IsSetFunctionFromTo pairs F Y E := ⟨fn.1,fn.2.1,fun p hp => by
    obtain_dep ⟨i,_,pi⟩ := fn.2.2 p hp
    exact ⟨i,(ran i).mpr ⟨p,pi⟩,pi⟩⟩
  have sur : M.IsSetSurjectiveOnto pairs F Y E := fun i hi => by
    obtain_dep ⟨p,pi⟩ := (ran i).mp hi
    exact ⟨p,fn.input_mem_of_pairMember pi,pi⟩
  have ef := ZF.finite_image_l pairs zf hw fin fe sur
  have ew : M.MemberSubset E w := fun i hi => ((ran i).mp hi).elim
    (fun p pi => fn.output_mem_of_pairMember pi)
  obtain_dep ⟨n,nw,bound⟩ := (fe_fin_iff_bound_l pairs zf hw ew).mp ef
  refine ⟨n,nw,?_⟩
  intro p hp
  obtain_dep ⟨i,_,pi⟩ := fn.2.2 p hp
  exact ⟨i,bound i ((ran i).mpr ⟨p,pi⟩),((law p i).mp pi).2⟩

/-- Actual reciprocal summability of the dyadic denominators implies
the original fixed-source dyadic budget. -/
theoremₛ reciprocal_to_source_budget {w K W X f : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W) (book : DyadicDenominatorBook_d pairs w K W f)
    (small : ReciprocalSmall_d pairs w X f) : SourceBudget_d pairs w X := by
  obtain_dep ⟨m,mw,bound⟩ := small
  refine ⟨m,mw,?_⟩
  intro n hn
  obtain_dep ⟨Y,yLaw⟩ := grid_prefix_exists Z X n
  have YX : M.MemberSubset Y X := fun p hp => ((yLaw p).mp hp).1
  obtain_dep ⟨R,rLaw⟩ := grid_prefix_exists Z W n
  have yf := ZF.finite_subset_l pairs zf (grid_prefix_finite Z hw hn grid rLaw)
    (fun p hp => (rLaw p).mpr ⟨sub p (YX p hp),((yLaw p).mp hp).2⟩)
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  have pf := ZF.finite_power_l zf pairs hw (show Finite_d pairs w n from ⟨n,hn,CantorMass.refl Z n⟩) pow
  obtain_dep ⟨Q,direct⟩ := direct_dyadic_mass_exists Z (X:=X) (n:=n)
  obtain_dep ⟨V,vprod⟩ := ZF.exists_cartesianProduct zf pairs Y P
  have qf : Finite_d pairs w Q := ZF.finite_subset_l pairs zf
    (ZF.finite_product_l pairs zf hw yf pf vprod) (fun q hq => by
      obtain_dep ⟨p,px,i,hi,a,B,pa,bn,bl,qp⟩ := (direct q).mp hq
      exact (vprod q).mpr ⟨p,(yLaw p).mpr ⟨px,i,hi,a,pa⟩,B,(pow B).mpr bn,qp⟩)
  have test : ReciprocalTest_d pairs w Y f P Q := by
    refine ⟨yf,pf,qf,?_,?_⟩
    · intro q hq
      obtain_dep ⟨p,px,i,hi,a,B,pa,bn,bl,qp⟩ := (direct q).mp hq
      exact ⟨p,(yLaw p).mpr ⟨px,i,hi,a,pa⟩,B,qp⟩
    · intro p py
      obtain_dep ⟨px,i,hi,a,pa⟩ := (yLaw p).mp py
      have iw := (hw.isOrdinal kp).transitive n hn i hi
      obtain_dep ⟨s,su,sw⟩ := hw.1.2 i iw
      have sn : M.MemberSubset s n := fun j hj => ((su j).mp hj).elim
        (((hw.isOrdinal kp).mem hn).transitive i hi j) (fun e => Z.1.eq_of_same_members j i e ▸ hi)
      obtainₛ T,tLaw := ⟪j ∈ n | j ∉ s⟫
      obtain_dep ⟨Pt,pt⟩ := ZF.exists_powerSet zf T
      obtain_dep ⟨Ps,ps⟩ := ZF.exists_powerSet zf s
      obtain_dep ⟨d,dw,pd⟩ := book.1.2.2 p (sub p px)
      obtain_dep ⟨g,gb⟩ := dyadic_denominator_size Z grid book pa su pd ps
      obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs Pt d
      obtain_dep ⟨U,prodU⟩ := ZF.exists_cartesianProduct zf pairs d Pt
      obtain_dep ⟨H,prodH⟩ := ZF.exists_cartesianProduct zf pairs Ps Pt
      have DP := CantorMass.trans Z (CantorMass.swap Z prodD prodU) (CantorMass.trans Z
        (CantorMass.product Z prodU prodH ⟨g,gb.1⟩ (CantorMass.refl Z Pt))
        (power_merge_injection Z sn tLaw ps pow pt prodH))
      exact ⟨Pt,d,D,direct_dyadic_section Z direct px hi pa su tLaw ((hw.isOrdinal kp).mem hn) pt,
        pd,prodD,DP⟩
  obtain_dep ⟨H,hprod,le⟩ := bound Y P Q YX test
  have xgrid := fun p hp => dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (sub p hp)
  obtain_dep ⟨T,mass⟩ := source_mass_exists Z w hw hn xgrid
  obtain_dep ⟨e,eb⟩ := (direct_dyadic_mass_eq Z direct mass).symm zf pairs
  exact ⟨T,P,H,mass,pow,hprod,CantorMass.trans Z ⟨e,eb.1⟩ le⟩

/-- Conversely every finite denominator test is bounded by the actual
dyadic budget after multiplying by one common power-set denominator.
Cancel that nonempty finite denominator inside the model. -/
theoremₛ source_budget_to_reciprocal {w K W X f : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W) (book : DyadicDenominatorBook_d pairs w K W f)
    (small : SourceBudget_d pairs w X) : ReciprocalSmall_d pairs w X f := by
  obtain_dep ⟨m,mw,bound⟩ := small
  refine ⟨m,mw,?_⟩
  intro Y D Q YX test
  obtain_dep ⟨n,hn,rows⟩ := finite_grid_row_bound Z hw grid test.1 (fun x hx => sub x (YX x hx))
  obtain_dep ⟨T,P,H,mass,pow,hprod,le⟩ := bound n hn
  obtain_dep ⟨Q',direct⟩ := direct_dyadic_mass_exists Z (X:=X) (n:=n)
  obtain_dep ⟨g,gb⟩ := direct_dyadic_mass_eq Z direct mass
  have qh := CantorMass.trans Z ⟨g,gb.1⟩ le
  obtain_dep ⟨QP,qprod⟩ := ZF.exists_cartesianProduct zf pairs Q P
  obtain_dep ⟨QD,rprod⟩ := ZF.exists_cartesianProduct zf pairs Q' D
  have compare : M.CardinalLessOrEqual pairs QP QD := by
    apply section_product_compare Z (Y:=Y) qprod rprod test.2.2.2.1
    intro p py
    obtain_dep ⟨i,hi,a,pa⟩ := rows p py
    have iw := (hw.isOrdinal kp).transitive n hn i hi
    obtain_dep ⟨s,su,sw⟩ := hw.1.2 i iw
    have sn : M.MemberSubset s n := fun j hj => ((su j).mp hj).elim
      (((hw.isOrdinal kp).mem hn).transitive i hi j) (fun e => Z.1.eq_of_same_members j i e ▸ hi)
    obtainₛ L,lLaw := ⟪j ∈ n | j ∉ s⟫
    obtain_dep ⟨Pt,pt⟩ := ZF.exists_powerSet zf L
    obtain_dep ⟨Ps,ps⟩ := ZF.exists_powerSet zf s
    obtain_dep ⟨A,C,R,sec,pc,rprod',rle⟩ := test.2.2.2.2 p py
    obtain_dep ⟨e,eb⟩ := (dyadic_denominator_size Z grid book pa su pc ps).symm zf pairs
    have sec' := direct_dyadic_section Z direct (YX p py) hi pa su lLaw ((hw.isOrdinal kp).mem hn) pt
    obtain_dep ⟨U,uProd⟩ := ZF.exists_cartesianProduct zf pairs A P
    obtain_dep ⟨V,vProd⟩ := ZF.exists_cartesianProduct zf pairs Pt D
    obtain_dep ⟨J,jProd⟩ := ZF.exists_cartesianProduct zf pairs Ps Pt
    obtain_dep ⟨U',u'Prod⟩ := ZF.exists_cartesianProduct zf pairs A J
    obtain_dep ⟨I,iProd⟩ := ZF.exists_cartesianProduct zf pairs A Ps
    obtain_dep ⟨U'',u''Prod⟩ := ZF.exists_cartesianProduct zf pairs I Pt
    obtain_dep ⟨W',w'Prod⟩ := ZF.exists_cartesianProduct zf pairs D Pt
    have UU := CantorMass.product Z uProd u'Prod (CantorMass.refl Z A)
      (power_split_injection Z sn lLaw ps pow pt jProd)
    have UA := CantorMass.unassoc Z iProd u''Prod jProd u'Prod
    have Ir := CantorMass.trans Z (CantorMass.product Z iProd rprod' (CantorMass.refl Z A) ⟨e,eb.1⟩) rle
    have WW := CantorMass.product Z u''Prod w'Prod Ir (CantorMass.refl Z Pt)
    exact ⟨A,Pt,U,V,sec,sec',uProd,vProd,
      CantorMass.trans Z UU (CantorMass.trans Z UA (CantorMass.trans Z WW (CantorMass.swap Z w'Prod vProd)))⟩
  obtain_dep ⟨HD,hdProd⟩ := ZF.exists_cartesianProduct zf pairs H D
  obtain_dep ⟨PD,pdProd⟩ := ZF.exists_cartesianProduct zf pairs P D
  obtain_dep ⟨DP,dpProd⟩ := ZF.exists_cartesianProduct zf pairs D P
  obtain_dep ⟨mPD,mpdProd⟩ := ZF.exists_cartesianProduct zf pairs m PD
  obtain_dep ⟨mDP,mdpProd⟩ := ZF.exists_cartesianProduct zf pairs m DP
  obtain_dep ⟨mD,mdProd⟩ := ZF.exists_cartesianProduct zf pairs m D
  obtain_dep ⟨mDP',mdp'Prod⟩ := ZF.exists_cartesianProduct zf pairs mD P
  have qHD := CantorMass.trans Z compare (CantorMass.product Z rprod hdProd qh (CantorMass.refl Z D))
  have qFinal := CantorMass.trans Z qHD
    (CantorMass.trans Z (CantorMass.assoc Z hprod hdProd pdProd mpdProd)
      (CantorMass.trans Z (CantorMass.product Z mpdProd mdpProd (CantorMass.refl Z m)
        (CantorMass.swap Z pdProd dpProd)) (CantorMass.unassoc Z mdProd mdp'Prod dpProd mdpProd)))
  have pf := ZF.finite_power_l zf pairs hw (show Finite_d pairs w n from ⟨n,hn,CantorMass.refl Z n⟩) pow
  obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
  have op := (pow o).mpr (fun x hx => (empty x hx).elim)
  exact ⟨mD,mdProd,CantorMass.divide_right Z hw test.2.2.1 pf op qprod mdp'Prod qFinal⟩

theorem dyadic_small_iff_reciprocal {w K W X f : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W) (book : DyadicDenominatorBook_d pairs w K W f) :
    DyadicSmall_d pairs w K W X ↔ ReciprocalSmall_d pairs w X f := by
  rw [dyadic_small_iff_source_budget Z hw grid sub]
  exact ⟨source_budget_to_reciprocal Z hw grid sub book,reciprocal_to_source_budget Z hw grid sub book⟩

#print axioms finite_grid_row_bound
#print axioms reciprocal_to_source_budget
#print axioms source_budget_to_reciprocal
#print axioms dyadic_small_iff_reciprocal
end Formalizations.MeetingMADNegativeInner
