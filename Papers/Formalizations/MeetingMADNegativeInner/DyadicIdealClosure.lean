import Formalizations.MeetingMADNegativeInner.DyadicTokenIdeal

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w K W X Y : M.Domain}

/-- The clipped and unclipped row descriptions agree on subsets of a
literal rank grid. In particular the same actual set, not merely its
internal cardinal, can be used in row-map uniformization. -/
theorem source_section_unclipped {i k R : M.Domain} (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo pairs K w w)
    (grid : ∀ p, M.mem p W ↔ DyadicGridPoint_d M w K p)
    (sub : M.MemberSubset X W) (ik : Entry_d M i k K) :
    DyadicSection_d M X k i R ↔ DyadicSection_d M X w i R := by
  have kw := fn.output_mem_of_pairMember ik
  have arity {a p} (xp : M.mem p X) (ip : KPair_d M p i a) : M.mem a k := by
    obtain ⟨j,hj,k',a',jk,ha,jp⟩ := (grid p).mp (sub p xp)
    obtain ⟨ei,ea⟩ := kpair_injective_l M jp ip
    subst j
    subst a'
    exact fn.1.2 i k' k jk ik ▸ ha
  constructor
  · intro hR a
    exact (hR a).trans ⟨fun ⟨ak,h⟩ => ⟨(hw.isOrdinal kp).transitive k kw a ak,h⟩,
      fun ⟨_,p,xp,ip⟩ => ⟨arity xp ip,p,xp,ip⟩⟩
  · intro hR a
    exact (hR a).trans ⟨fun ⟨_,p,xp,ip⟩ => ⟨arity xp ip,p,xp,ip⟩,
      fun ⟨ak,h⟩ => ⟨(hw.isOrdinal kp).transitive k kw a ak,h⟩⟩

theorem finite_cardinal_rep {R : M.Domain} (hw : M.IsOmega w) (fin : Finite_d pairs w R) :
    ∃ r, M.mem r w ∧ M.IsCardinalOf pairs r R := by
  obtain_dep ⟨r,card⟩ := ZFC.cardinal_rep_l pairs Z R
  obtain ⟨m,hm,F,hF⟩ := fin
  obtain ⟨G,hG⟩ := card.2
  have bound := ZF.exists_compositionInjection zf pairs hG.1 hF
  have rw : M.mem r w := by
    rcases KP.ordinal_trichotomy_l kp card.1.1 (hw.isOrdinal kp) with e | h | h
    · exact (ZF.omega_not_le_finite_l pairs zf hw m hm (e ▸ bound)).elim
    · exact h
    · obtain ⟨H,hH⟩ := ZF.exists_inclusionInjection zf pairs (card.1.1.transitive w h)
      obtain ⟨J,hJ⟩ := bound
      exact (ZF.omega_not_le_finite_l pairs zf hw m hm
        (ZF.exists_compositionInjection zf pairs hH hJ)).elim
  exact ⟨r,rw,card⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicRowCard_d / dyadicRowCard_m (w X i r) in M using I :=
  ⟪∃ R, dyadicSection_sat_l(X,w,i,R) ∧ Formula.satisfies_isCardinalOf_iff(r,R)⟫

/-- The rank of every row is chosen as an actual function ω→ω.
No appeal to external standardness of the natural numbers. -/
theorem source_row_cardinals (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo pairs K w w)
    (grid : ∀ p, M.mem p W ↔ DyadicGridPoint_d M w K p)
    (sub : M.MemberSubset X W) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ ∀ i r, Entry_d M i r f →
      DyadicRowCard_d pairs w X i r := by
  let ρ := ((Definable.nilEnv w).push w).push X
  let φ : BinarySchema 2 := {code := closedₛ dyadicRowCard_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i r : φ.denote ρ i r ↔ DyadicRowCard_d pairs w X i r :=
    readₛ dyadicRowCard_sat_l pairs Z.1 ((ρ.push i).push r) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn',law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=w) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := fn.2.2 i hi
    obtain ⟨R,hR⟩ := dyadic_section_exists Z X i k
    have Rk : M.MemberSubset R k := fun a ha => ((hR a).mp ha).1
    have fin : Finite_d pairs w R := ⟨k,hk,CantorMass.inc Z Rk⟩
    obtain ⟨r,hr,card⟩ := finite_cardinal_rep Z hw fin
    exact ⟨r,hr,(read i r).mpr ⟨R,(source_section_unclipped Z hw fn grid sub ik).mp hR,card⟩⟩)
  exact ⟨f,fn',fun i r ir => (read i r).mp (law i r ir)⟩

/-- Equivalence of the two formulations of the genuine summable ideal:
row-cardinal budget and direct finite-token numerator. -/
theorem dyadic_small_iff_source_budget (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W) :
    DyadicSmall_d pairs w K W X ↔ SourceBudget_d pairs w X := by
  obtain ⟨Kfn,Kar,gW⟩ := grid
  have xgrid : ∀ p, M.mem p X → ∃ i a, M.mem i w ∧ M.mem a w ∧ KPair_d M p i a :=
    fun p hp => dyadic_grid_point_bound Z w hw Kfn gW p (sub p hp)
  constructor
  · rintro ⟨_,f,⟨fn,L,hL,budget⟩,_,bound⟩
    obtain ⟨Y,gY⟩ := rank_grid_exists Z w hw fn
    have avail i (hi : M.mem i w) : ∃ g, DyadicRowInject_d pairs w X Y i g := by
      obtain_dep ⟨k,_,ik⟩ := Kfn.2.2 i hi
      obtain_dep ⟨r,_,ir⟩ := fn.2.2 i hi
      obtain ⟨R,hR,g,inj⟩ := bound i k r ik ir
      exact ⟨g,R,r,(source_section_unclipped Z hw Kfn gW sub ik).mp hR,
        rank_grid_section Z w hw fn gY ir,inj⟩
    refine ⟨L,hL,fun n hn => ?_⟩
    obtain_dep ⟨T,P,H,code,pow,prod,le⟩ := budget n hn
    obtain ⟨U,hU⟩ := source_mass_exists Z w hw hn xgrid
    have code' := (source_mass_rank_iff Z w hw hn fn gY).mpr code
    exact ⟨U,P,H,hU,pow,prod,CantorMass.trans Z
      (source_mass_transport Z w hw hn xgrid avail hU code') le⟩
  · rintro ⟨L,hL,budget⟩
    obtain ⟨f,fn,card⟩ := source_row_cardinals Z hw Kfn gW sub
    obtain ⟨Y,gY⟩ := rank_grid_exists Z w hw fn
    have ygrid := dyadic_grid_point_bound Z w hw fn gY
    have avail i (hi : M.mem i w) : ∃ g, DyadicRowInject_d pairs w Y X i g := by
      obtain_dep ⟨r,_,ir⟩ := fn.2.2 i hi
      obtain ⟨R,hR,_,g,bijection⟩ := card i r ir
      exact ⟨g,r,R,rank_grid_section Z w hw fn gY ir,hR,bijection.1⟩
    refine ⟨sub,f,⟨fn,L,hL,fun n hn => ?_⟩,fn,fun i k r ik ir => ?_⟩
    · obtain_dep ⟨T,P,H,code,pow,prod,le⟩ := budget n hn
      obtain ⟨U,hU⟩ := source_mass_exists Z w hw hn ygrid
      exact ⟨U,P,H,(source_mass_rank_iff Z w hw hn fn gY).mp hU,pow,prod,
        CantorMass.trans Z (source_mass_transport Z w hw hn ygrid avail hU code) le⟩
    · obtain ⟨R,hR,c⟩ := card i r ir
      obtain ⟨g,inj⟩ := c.2.symm zf pairs
      exact ⟨R,(source_section_unclipped Z hw Kfn gW sub ik).mpr hR,g,inj.1⟩

/-- A single uniform finite bound for two literal token budgets.
This is actual cardinal arithmetic with the common denominator P(n). -/
theorem source_budget_union {U : M.Domain} (hw : M.IsOmega w)
    (hu : M.IsUnionOfTwo U X Y)
    (ugrid : ∀ p, M.mem p U → ∃ i a, M.mem i w ∧ M.mem a w ∧ KPair_d M p i a)
    (x : SourceBudget_d pairs w X) (y : SourceBudget_d pairs w Y) : SourceBudget_d pairs w U := by
  obtain ⟨K,hK,left⟩ := x
  obtain ⟨L,hL,right⟩ := y
  obtain ⟨N,hN,kN,lN⟩ : ∃ N, M.mem N w ∧ M.MemberSubset K N ∧ M.MemberSubset L N := by
    let o := hw.isOrdinal kp
    rcases o.compare_eq_l Z.1 hK hL with eq | lt | gt
    · subst L
      exact ⟨K,hK,fun _ h => h,fun _ h => h⟩
    · exact ⟨L,hL,(o.mem hL).transitive K lt,fun _ h => h⟩
    · exact ⟨K,hK,fun _ h => h,(o.mem hK).transitive L gt⟩
  obtain_dep ⟨a,empty,ha⟩ := hw.1.1
  obtain_dep ⟨b,hb,wb⟩ := hw.1.2 a ha
  obtain_dep ⟨I,hI,wI⟩ := hw.1.2 b wb
  have aI : M.mem a I := (hI a).mpr (.inl hb.predecessor_mem)
  have bI := hI.predecessor_mem
  have ne : a ≠ b := fun e => empty a (e.symm ▸ hb.predecessor_mem)
  obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs I N
  obtain ⟨J,hJ,dJ⟩ := ZF.finite_product_l pairs zf hw
    (show Finite_d pairs w I from ⟨I,wI,CantorMass.refl Z I⟩)
    (show Finite_d pairs w N from ⟨N,hN,CantorMass.refl Z N⟩) prodD
  refine ⟨J,hJ,fun n hn => ?_⟩
  obtain_dep ⟨T,P,H,code,pow,prod,hsize⟩ := left n hn
  obtain_dep ⟨T',P',H',code',pow',prod',hsize'⟩ := right n hn
  have eq : P = P' := Z.1.eq_of_same_members P P' (fun t => (pow t).trans (pow' t).symm)
  subst P'
  obtain ⟨V,hV⟩ := source_mass_exists Z w hw hn ugrid
  have cover p (hp : M.mem p V) : M.mem p T ∨ M.mem p T' := by
    obtain ⟨i,hi,a,B,q,⟨s,hs,sa⟩,bn,bl,aq,iq⟩ := (hV p).mp hp
    exact ((hu s).mp hs).elim
      (fun sx => .inl ((code p).mpr ⟨i,hi,a,B,q,⟨s,sx,sa⟩,bn,bl,aq,iq⟩))
      (fun sy => .inr ((code' p).mpr ⟨i,hi,a,B,q,⟨s,sy,sa⟩,bn,bl,aq,iq⟩))
  obtain_dep ⟨H0,prod0⟩ := ZF.exists_cartesianProduct zf pairs N P
  have t0 := CantorMass.trans Z hsize (CantorMass.product Z prod prod0
    (CantorMass.inc Z kN) (CantorMass.refl Z P))
  have t'0 := CantorMass.trans Z hsize' (CantorMass.product Z prod' prod0
    (CantorMass.inc Z lN) (CantorMass.refl Z P))
  obtain_dep ⟨F,prodF⟩ := ZF.exists_cartesianProduct zf pairs I H0
  have mid : M.CardinalLessOrEqual pairs V F := by
    -- Use the actual tagged union of the two bounding injections.
    obtain ⟨f,hf⟩ := t0
    obtain ⟨g,hg⟩ := t'0
    obtainₛ j,fn,edge := ⟪p ∈ V ↦ z ∈ F |
      (p ∈ T ∧ ∃ x, entry_sat_l(p,x,f) ∧ kpair_sat_l(z,a,x)) ∨
      (p ∉ T ∧ ∃ x, entry_sat_l(p,x,g) ∧ kpair_sat_l(z,b,x))⟫ using pairs
    case total =>
      intro p hp
      by_cases h : M.mem p T
      · obtain_dep ⟨x,_,px⟩ := hf.1.2.2 p h
        obtain_dep ⟨v,vx⟩ := pairs.total a x
        exact ⟨v,.inl ⟨h,x,px,vx⟩⟩
      · obtain_dep ⟨x,_,px⟩ := hg.1.2.2 p ((cover p hp).resolve_left h)
        obtain_dep ⟨v,vx⟩ := pairs.total b x
        exact ⟨v,.inr ⟨h,x,px,vx⟩⟩
    case unique =>
      rintro p _ v v' (⟨h,x,px,vx⟩ | ⟨h,x,px,vx⟩) (⟨h',y,py,vy⟩ | ⟨h',y,py,vy⟩)
      · have eq := hf.1.1.2 p x y px py
        subst y
        exact kpair_unique_l M Z.1 vx vy
      · exact (h' h).elim
      · exact (h h').elim
      · have eq := hg.1.1.2 p x y px py
        subst y
        exact kpair_unique_l M Z.1 vx vy
    case bound =>
      rintro p v _ (⟨h,x,px,vx⟩ | ⟨h,x,px,vx⟩)
      · exact (prodF v).mpr ⟨a,aI,x,hf.1.output_mem_of_pairMember px,vx⟩
      · exact (prodF v).mpr ⟨b,bI,x,hg.1.output_mem_of_pairMember px,vx⟩
    refine ⟨j,fn,fun p q v pv qv => ?_⟩
    rcases ((edge p v).mp pv).2 with ⟨_,i,pi,vi⟩ | ⟨_,i,pi,vi⟩ <;>
      rcases ((edge q v).mp qv).2 with ⟨_,j,qj,vj⟩ | ⟨_,j,qj,vj⟩
    · exact hf.2 p q i pi ((kpair_injective_l M vi vj).2.symm ▸ qj)
    · exact (ne (kpair_injective_l M vi vj).1).elim
    · exact (ne (kpair_injective_l M vj vi).1).elim
    · exact hg.2 p q i pi ((kpair_injective_l M vi vj).2.symm ▸ qj)
  obtain_dep ⟨G,prodG⟩ := ZF.exists_cartesianProduct zf pairs D P
  obtain_dep ⟨H1,prodH1⟩ := ZF.exists_cartesianProduct zf pairs J P
  exact ⟨V,P,H1,hV,pow,prodH1,CantorMass.trans Z mid
    (CantorMass.trans Z (CantorMass.unassoc Z prodD prodG prod0 prodF)
      (CantorMass.product Z prodG prodH1 dJ (CantorMass.refl Z P)))⟩

theorem dyadic_small_union {U : M.Domain} (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (hu : M.IsUnionOfTwo U X Y) (x : DyadicSmall_d pairs w K W X)
    (y : DyadicSmall_d pairs w K W Y) : DyadicSmall_d pairs w K W U := by
  have sub : M.MemberSubset U W := fun p hp => ((hu p).mp hp).elim (x.1 p) (y.1 p)
  exact (dyadic_small_iff_source_budget Z hw grid sub).mpr
    (source_budget_union Z hw hu (fun p hp => dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (sub p hp))
      ((dyadic_small_iff_source_budget Z hw grid x.1).mp x)
      ((dyadic_small_iff_source_budget Z hw grid y.1).mp y))

end Formalizations.MeetingMADNegativeInner
