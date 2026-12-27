import Formalizations.MeetingMADNegativeInner.DyadicTallIdeal

/-! A lower bound for the literal token mass of the whole dyadic grid.
This pays properness using actual finite cardinal cancellation in the
model, without invoking standard arithmetic of its ω. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicPowerDecode_d / dyadicPowerDecode_m (K i g) in M using I :=
  ⟪∃ k P, entry_sat_l(i,k,K) ∧ Formula.satisfies_isPowerSet_iff(P,i) ∧
    Formula.satisfies_isBijectionFromTo_iff(g,P,k)⟫

variable {w K W : M.Domain}

/-- Choose one actual row decoder P(i)→K(i) for each i, using a single
internal book of graphs, not an external countable family. -/
theorem dyadic_power_decode_book (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W) :
    ∃ J, ∀ i, M.mem i w → ∃ g, Entry_d M i g J ∧ DyadicPowerDecode_d pairs K i g ∧
      ∀ h, Entry_d M i h J → h = g := by
  obtain_dep ⟨B,powB⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct zf pairs B w
  obtain_dep ⟨U,powU⟩ := ZF.exists_powerSet zf D
  let ρ := (Definable.nilEnv K).push K
  let φ : BinarySchema 1 := {code := closedₛ dyadicPowerDecode_m (.bound 2) (.bound 1) .newest}
  have read i g : φ.denote ρ i g ↔ DyadicPowerDecode_d pairs K i g :=
    readₛ dyadicPowerDecode_sat_l pairs Z.1 ((ρ.push i).push g) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=U) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := grid.1.2.2 i hi
    obtain ⟨P,pow,card⟩ := grid.2.1 i k ik
    obtain ⟨g,b⟩ := card.2.symm zf pairs
    have sub : M.MemberSubset g D := by
      intro q hq
      obtain ⟨S,a,sa⟩ := b.1.1.1.1 q hq
      have e : Entry_d M S a g := ⟨q,sa,hq⟩
      exact (prod q).mpr ⟨S,(powB S).mpr (fun x hx => (hw.isOrdinal kp).transitive i hi x
        ((pow S).mp (b.1.1.input_mem_of_pairMember e) x hx)),a,
        (hw.isOrdinal kp).transitive k hk a (b.1.1.output_mem_of_pairMember e),sa⟩
    exact ⟨g,(powU g).mpr sub,(read i g).mpr ⟨k,P,ik,pow,b⟩⟩)
  refine ⟨J,fun i hi => ?_⟩
  obtain_dep ⟨g,_,ig⟩ := fn.2.2 i hi
  exact ⟨g,ig,(read i g).mp (law i g ig),fun h ih => fn.1.2 i h g ih ig⟩

variable (M : Structure.{u}) in
set_predicate DyadicLowerTransport_d / dyadicLowerTransport_m (J n o s p v) in M :=
  ⟪∃ i S L B g a q t, kpair_sat_l(p,i,S) ∧ i ∈ n ∧ S ⊆ n ∧
    (∀ x, x ∈ L ↔ x ∈ S ∧ x ∈ i) ∧ (∀ x, x ∈ B ↔ x ∈ S ∧ i ∈ x) ∧
    entry_sat_l(i,g,J) ∧ entry_sat_l(L,a,g) ∧ kpair_sat_l(q,a,B) ∧ kpair_sat_l(t,i,q) ∧
    ((i ∈ S ∧ kpair_sat_l(v,s,t)) ∨ (i ∉ S ∧ kpair_sat_l(v,o,t)))⟫

/-- For each i<n, split an arbitrary S⊆n into its lower and upper
parts at i. Decode the lower subset to the row index a∈K(i); retain
the upper subset as the token tail B; preserve the one lost bit as
one of the two tags o,s. This injects n×P(n) into 2×tokens(W,n). -/
theorem dyadic_full_grid_mass_lower {n T P H I V o s : M.Domain} (hw : M.IsOmega w)
    (hn : M.mem n w) (grid : DyadicGrid_d pairs w K W)
    (mass : SourceMass_d M W n T) (pow : M.IsPowerSetOf P n)
    (prod : M.IsCartesianProduct pairs H n P)
    (op : M.mem o I) (sp : M.mem s I) (ne : o ≠ s)
    (prodV : M.IsCartesianProduct pairs V I T) : M.CardinalLessOrEqual pairs H V := by
  classical
  obtain ⟨J,book⟩ := dyadic_power_decode_book Z hw grid
  have getBook {i} (hi : M.mem i n) : ∃ g k P', Entry_d M i g J ∧ Entry_d M i k K ∧
      M.IsPowerSetOf P' i ∧ M.IsSetBijectionFromTo pairs g P' k ∧
      ∀ h, Entry_d M i h J → h = g := by
    obtain ⟨g,ig,⟨k,P',ik,pow',b⟩,uniq⟩ := book i ((hw.isOrdinal kp).transitive n hn i hi)
    exact ⟨g,k,P',ig,ik,pow',b,uniq⟩
  have makeToken {i S L B g a q t} (hi : M.mem i n) (Sn : M.MemberSubset S n)
      (l : ∀ x, M.mem x L ↔ M.mem x S ∧ M.mem x i)
      (b : ∀ x, M.mem x B ↔ M.mem x S ∧ M.mem i x)
      (ig : Entry_d M i g J) (La : Entry_d M L a g)
      (aq : KPair_d M q a B) (it : KPair_d M t i q) : M.mem t T := by
    obtain ⟨g',k,P',ig',ik,pow',b',uniq⟩ := getBook hi
    have e := uniq g ig
    subst g
    obtain_dep ⟨p,pa⟩ := pairs.total i a
    have pw : M.mem p W := (grid.2.2 p).mpr ⟨i,(hw.isOrdinal kp).transitive n hn i hi,k,a,ik,
      b'.1.1.output_mem_of_pairMember La,pa⟩
    exact (mass t).mpr ⟨i,hi,a,B,q,⟨p,pw,pa⟩,fun x hx => Sn x ((b x).mp hx).1,
      fun x hx => ((b x).mp hx).2,aq,it⟩
  obtainₛ F,fn,law := ⟪p ∈ H ↦ v ∈ V | dyadicLowerTransport_sat_l(J,n,o,s,p,v)⟫ using pairs
  case total =>
    intro p ph
    obtain ⟨i,hi,S,SP,ip⟩ := (prod p).mp ph
    obtainₛ L,l := ⟪x ∈ S | x ∈ i⟫
    obtainₛ B,b := ⟪x ∈ S | i ∈ x⟫
    obtain ⟨g,k,P',ig,ik,pow',bij,_⟩ := getBook hi
    obtain_dep ⟨a,ak,La⟩ := bij.1.1.2.2 L ((pow' L).mpr (fun x hx => ((l x).mp hx).2))
    obtain_dep ⟨q,aq⟩ := pairs.total a B
    obtain_dep ⟨t,it⟩ := pairs.total i q
    by_cases h : M.mem i S
    · obtain_dep ⟨v,vt⟩ := pairs.total s t
      exact ⟨v,i,S,L,B,g,a,q,t,ip,hi,(pow S).mp SP,l,b,ig,La,aq,it,.inl ⟨h,vt⟩⟩
    · obtain_dep ⟨v,vt⟩ := pairs.total o t
      exact ⟨v,i,S,L,B,g,a,q,t,ip,hi,(pow S).mp SP,l,b,ig,La,aq,it,.inr ⟨h,vt⟩⟩
  case unique =>
    rintro p _ v v' ⟨i,S,L,B,g,a,q,t,ip,hi,Sn,l,b,ig,La,aq,it,h⟩
      ⟨i',S',L',B',g',a',q',t',ip',hi',Sn',l',b',ig',La',aq',it',h'⟩
    obtain ⟨ei,eS⟩ := kpair_injective_l M ip ip'
    subst i'
    subst S'
    have eL := Z.1.eq_of_same_members L L' (fun x => (l x).trans (l' x).symm)
    have eB := Z.1.eq_of_same_members B B' (fun x => (b x).trans (b' x).symm)
    subst L'
    subst B'
    obtain ⟨g₀,k,P',ig₀,ik,pow',bij,uniq⟩ := getBook hi
    have eg := uniq g ig
    have eg' := uniq g' ig'
    subst g
    subst g'
    have ea := bij.1.1.1.2 L a a' La La'
    subst a'
    have eq := kpair_unique_l M Z.1 aq aq'
    subst q'
    have et := kpair_unique_l M Z.1 it it'
    subst t'
    rcases h with ⟨h,vt⟩ | ⟨h,vt⟩ <;> rcases h' with ⟨hh,vt'⟩ | ⟨hh,vt'⟩
    · exact kpair_unique_l M Z.1 vt vt'
    · exact (hh h).elim
    · exact (h hh).elim
    · exact kpair_unique_l M Z.1 vt vt'
  case bound =>
    rintro p v _ ⟨i,S,L,B,g,a,q,t,ip,hi,Sn,l,b,ig,La,aq,it,h⟩
    have tt := makeToken hi Sn l b ig La aq it
    rcases h with ⟨_,vt⟩ | ⟨_,vt⟩
    · exact (prodV v).mpr ⟨s,sp,t,tt,vt⟩
    · exact (prodV v).mpr ⟨o,op,t,tt,vt⟩
  refine ⟨F,fn,fun p p' v pv p'v => ?_⟩
  obtain ⟨i,S,L,B,g,a,q,t,ip,hi,Sn,l,b,ig,La,aq,it,h⟩ := ((law p v).mp pv).2
  obtain ⟨i',S',L',B',g',a',q',t',ip',hi',Sn',l',b',ig',La',aq',it',h'⟩ := ((law p' v).mp p'v).2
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
  obtain ⟨ea,eB⟩ := kpair_injective_l M aq aq'
  subst a'
  subst B'
  obtain ⟨g₀,k,P',ig₀,ik,pow',bij,uniq⟩ := getBook hi
  have eg := uniq g ig
  have eg' := uniq g' ig'
  subst g
  subst g'
  have eL := bij.1.2 L L' a La La'
  subst L'
  have eS : S = S' := by
    apply Z.1.eq_of_same_members
    intro x
    by_cases xn : M.mem x n
    · rcases (hw.members_areOrdinals kp n hn).compare_eq_l Z.1 xn hi with eq | xi | ix
      · exact eq ▸ bit
      · exact ⟨fun h => ((l' x).mp ((l x).mpr ⟨h,xi⟩)).1,
          fun h => ((l x).mp ((l' x).mpr ⟨h,xi⟩)).1⟩
      · exact ⟨fun h => ((b' x).mp ((b x).mpr ⟨h,ix⟩)).1,
          fun h => ((b x).mp ((b' x).mpr ⟨h,ix⟩)).1⟩
    · exact ⟨fun h => (xn (Sn x h)).elim,fun h => (xn (Sn' x h)).elim⟩
  subst S'
  exact kpair_unique_l M Z.1 ip ip'

/-- No uniform finite charge can cover the entire canonical grid.
Each row has exact weight one-half, expressed by the tagged injection
and actual finite cardinal cancellation. -/
theorem dyadic_grid_not_small (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W) :
    ¬ DyadicSmall_d pairs w K W W := by
  intro small
  obtain ⟨K₀,hK₀,budget⟩ := (dyadic_small_iff_source_budget Z hw grid (fun _ h => h)).mp small
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨s,succ,hs⟩ := hw.1.2 o ho
  obtain_dep ⟨I,Isucc,hI⟩ := hw.1.2 s hs
  have oi : M.mem o I := (Isucc o).mpr (.inl succ.predecessor_mem)
  have si := Isucc.predecessor_mem
  have ne : o ≠ s := fun eq => empty o (eq.symm ▸ succ.predecessor_mem)
  obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs I K₀
  obtain ⟨J,hJ,dJ⟩ := ZF.finite_product_l pairs zf hw
    (show Finite_d pairs w I from ⟨I,hI,CantorMass.refl Z I⟩)
    (show Finite_d pairs w K₀ from ⟨K₀,hK₀,CantorMass.refl Z K₀⟩) prodD
  obtain_dep ⟨n,nsucc,hn⟩ := hw.1.2 J hJ
  obtain ⟨T,P,H,mass,pow,prod,th⟩ := budget n hn
  obtain_dep ⟨U,prodU⟩ := ZF.exists_cartesianProduct zf pairs n P
  obtain_dep ⟨V,prodV⟩ := ZF.exists_cartesianProduct zf pairs I T
  have uv := dyadic_full_grid_mass_lower Z hw hn grid mass pow prodU oi si ne prodV
  obtain_dep ⟨E,prodE⟩ := ZF.exists_cartesianProduct zf pairs I H
  obtain_dep ⟨G,prodG⟩ := ZF.exists_cartesianProduct zf pairs D P
  obtain_dep ⟨H',prodH'⟩ := ZF.exists_cartesianProduct zf pairs J P
  have uh' := CantorMass.trans Z uv (CantorMass.trans Z
    (CantorMass.product Z prodV prodE (CantorMass.refl Z I) th)
    (CantorMass.trans Z (CantorMass.unassoc Z prodD prodG prod prodE)
      (CantorMass.product Z prodG prodH' dJ (CantorMass.refl Z P))))
  have finN : Finite_d pairs w n := ⟨n,hn,CantorMass.refl Z n⟩
  have finP := ZF.finite_power_l zf pairs hw finN pow
  have oP : M.mem o P := (pow o).mpr (fun _ h => (empty _ h).elim)
  exact ZF.finite_ordinal_not_le_l pairs zf hw n hn J nsucc.predecessor_mem
    (CantorMass.divide_right Z hw finN finP oP prodU prodH' uh')

/-- The literal source is an actual tall proper nonprincipal ideal on an
actual countably infinite set, throughout arbitrary ZFC models. -/
theorem canonical_dyadic_tall_proper_ideal (hw : M.IsOmega w)
    (grid : DyadicGrid_d pairs w K W) :
    M.Equinumerous pairs w W ∧ ∃ J, Id_ideal_d W J ∧ Id_nonprincipal_d W J ∧
      (∀ X, M.mem X J ↔ DyadicSmall_d pairs w K W X) ∧
      ∀ X, M.MemberSubset X W → ¬ Finite_d pairs w X → ∃ Y, M.MemberSubset Y X ∧
        ¬ Finite_d pairs w Y ∧ M.mem Y J := by
  obtain ⟨J,base,nonprincipal,law,tall⟩ := dyadic_ideal_base Z hw grid
  exact ⟨dyadic_grid_countably_infinite Z hw grid,J,
    ⟨base,fun h => dyadic_grid_not_small Z hw grid ((law W).mp h)⟩,nonprincipal,law,tall⟩

end Formalizations.MeetingMADNegativeInner
