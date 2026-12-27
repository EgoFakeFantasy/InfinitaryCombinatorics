import Formalizations.MeetingMADNegativeInner.FixedDyadicSource
import MassCancel

/-! Direct token expression for the fixed source budget. The token
injections use actual internal families of row maps, rather than
external simultaneous choices over the model's natural numbers. -/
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
set_predicate SourceToken_d / sourceToken_m (X n p) in M :=
  ⟪∃ i ∈ n, ∃ a B q, (∃ s ∈ X, kpair_sat_l(s,i,a)) ∧ B ⊆ n ∧
    (∀ j ∈ B, i ∈ j) ∧ kpair_sat_l(q,a,B) ∧ kpair_sat_l(p,i,q)⟫

variable (M : Structure.{u}) in
set_predicate SourceMass_d / sourceMass_m (X n T) in M :=
  ⟪∀ p, p ∈ T ↔ sourceToken_sat_l(X,n,p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SourceBudget_d / sourceBudget_m (w X) in M using I :=
  ⟪∃ K ∈ w, ∀ n ∈ w, ∃ T P H, sourceMass_sat_l(X,n,T) ∧
    Formula.satisfies_isPowerSet_iff(P,n) ∧ Formula.satisfies_isCartesianProduct_iff(H,K,P) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(T,H)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicRowInject_d / dyadicRowInject_m (w X Y n g) in M using I :=
  ⟪∃ R S, dyadicSection_sat_l(X,w,n,R) ∧ dyadicSection_sat_l(Y,w,n,S) ∧
    Formula.satisfies_isInjectionFromTo_iff(g,R,S)⟫

variable (w : M.Domain)

theorem rank_grid_exists {f : M.Domain} (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo pairs f w w) :
    ∃ W, ∀ p, M.mem p W ↔ DyadicGridPoint_d M w f p := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtainₛ W,law := ⟪p ∈ P | dyadicGridPoint_sat_l(w,f,p)⟫
  refine ⟨W,fun p => ⟨fun h => ((law p).mp h).2,?_⟩⟩
  rintro ⟨n,hn,k,a,e,ha,hp⟩
  have kw := fn.output_mem_of_pairMember e
  have aw := (hw.isOrdinal kp).transitive k kw a ha
  exact (law p).mpr ⟨(prod p).mpr ⟨n,hn,a,aw,hp⟩,n,hn,k,a,e,ha,hp⟩

theorem rank_grid_section {f W n r : M.Domain} (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo pairs f w w)
    (grid : ∀ p, M.mem p W ↔ DyadicGridPoint_d M w f p)
    (e : Entry_d M n r f) : DyadicSection_d M W w n r := by
  intro a
  refine ⟨fun ha => ?_,fun h => ?_⟩
  · obtain_dep ⟨p,hp⟩ := pairs.total n a
    exact ⟨(hw.isOrdinal kp).transitive r (fn.output_mem_of_pairMember e) a ha,
      p,(grid p).mpr ⟨n,fn.input_mem_of_pairMember e,r,a,e,ha,hp⟩,hp⟩
  · obtain ⟨_,p,hp,hpa⟩ := h
    obtain ⟨i,hi,k,b,ik,hb,ip⟩ := (grid p).mp hp
    obtain ⟨ei,eb⟩ := kpair_injective_l M ip hpa
    subst i
    subst b
    exact fn.1.2 n k r ik e ▸ hb

theorem dyadic_grid_point_bound {f W : M.Domain} (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo pairs f w w)
    (grid : ∀ p, M.mem p W ↔ DyadicGridPoint_d M w f p) :
    ∀ p, M.mem p W → ∃ i a, M.mem i w ∧ M.mem a w ∧ KPair_d M p i a := by
  intro p hp
  obtain ⟨i,hi,r,a,ir,ar,pa⟩ := (grid p).mp hp
  exact ⟨i,a,hi,(hw.isOrdinal kp).transitive r (fn.output_mem_of_pairMember ir) a ar,pa⟩

include Z in
/-- The actual token set exists for each finite prefix of any grid subset. -/
theorem source_mass_exists {X n : M.Domain} (_hw : M.IsOmega w) (_hn : M.mem n w)
    (sub : ∀ p, M.mem p X → ∃ i a, M.mem i w ∧ M.mem a w ∧ KPair_d M p i a) :
    ∃ T, SourceMass_d M X n T := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨R,prod⟩ := ZF.exists_cartesianProduct zf pairs w P
  obtain_dep ⟨L,prodL⟩ := ZF.exists_cartesianProduct zf pairs n R
  obtainₛ T,law := ⟪p ∈ L | sourceToken_sat_l(X,n,p)⟫
  refine ⟨T,fun p => ⟨fun hp => ((law p).mp hp).2,fun ht => (law p).mpr ⟨?_,ht⟩⟩⟩
  obtain ⟨i,hi,a,B,q,⟨s,hx,sa⟩,bn,_,aq,iq⟩ := ht
  obtain ⟨i',a',_,aw,pair⟩ := sub s hx
  have eq := (kpair_injective_l M pair sa).2
  exact (prodL p).mpr ⟨i,hi,q,(prod q).mpr ⟨a,eq ▸ aw,B,(pow B).mpr bn,aq⟩,iq⟩

theorem source_mass_rank_iff {f W n T : M.Domain} (hw : M.IsOmega w) (hn : M.mem n w)
    (_fn : M.IsSetFunctionFromTo pairs f w w)
    (grid : ∀ p, M.mem p W ↔ DyadicGridPoint_d M w f p) :
    SourceMass_d M W n T ↔ DyadicMassCode_d M f n T := by
  have tok p : SourceToken_d M W n p ↔ DyadicToken_d M f n p := by
    constructor
    · rintro ⟨i,hi,a,B,q,⟨s,hs,sa⟩,bn,bl,aq,iq⟩
      obtain ⟨j,hj,r,a',jr,ar,sj⟩ := (grid s).mp hs
      obtain ⟨ej,ea⟩ := kpair_injective_l M sj sa
      subst j
      subst a'
      exact ⟨i,hi,r,a,B,q,jr,ar,bn,bl,aq,iq⟩
    · rintro ⟨i,hi,r,a,B,q,ir,ar,bn,bl,aq,iq⟩
      obtain_dep ⟨s,sa⟩ := pairs.total i a
      exact ⟨i,hi,a,B,q,⟨s,(grid s).mpr ⟨i,(hw.isOrdinal kp).transitive n hn i hi,
        r,a,ir,ar,sa⟩,sa⟩,bn,bl,aq,iq⟩
  exact ⟨fun h p => (h p).trans (tok p),fun h p => (h p).trans (tok p).symm⟩

/-- Choose ALL row injections using the actual powerset of ω×ω.
This is the crucial internal uniformization, not a metatheoretic
sequence of graphs that might fail to be an element. -/
theorem row_injection_book {X Y : M.Domain} (avail : ∀ i, M.mem i w →
    ∃ g, DyadicRowInject_d pairs w X Y i g) :
    ∃ J, ∀ i, M.mem i w → ∃ g, Entry_d M i g J ∧ DyadicRowInject_d pairs w X Y i g ∧
      ∀ h, Entry_d M i h J → h = g := by
  obtain_dep ⟨U,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf U
  let ρ := (((Definable.nilEnv w).push w).push X).push Y
  let φ : BinarySchema 3 := {code := closedₛ dyadicRowInject_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i g : φ.denote ρ i g ↔ DyadicRowInject_d pairs w X Y i g :=
    readₛ dyadicRowInject_sat_l pairs Z.1 ((ρ.push i).push g) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=P) (by
    intro i hi
    obtain ⟨g,R,S,hR,hS,inj⟩ := avail i hi
    have gp : M.mem g P := (pow g).mpr (fun p hp => by
      obtain ⟨a,b,ab⟩ := inj.1.1.1 p hp
      have e : Entry_d M a b g := ⟨p,ab,hp⟩
      exact (prod p).mpr ⟨a,((hR a).mp (inj.1.input_mem_of_pairMember e)).1,
        b,((hS b).mp (inj.1.output_mem_of_pairMember e)).1,ab⟩)
    exact ⟨g,gp,(read i g).mpr ⟨R,S,hR,hS,inj⟩⟩)
  refine ⟨J,fun i hi => ?_⟩
  obtain_dep ⟨g,_,ig⟩ := fn.2.2 i hi
  exact ⟨g,ig,(read i g).mp (law i g ig),fun h ih => fn.1.2 i h g ih ig⟩

variable (M : Structure.{u}) in
set_predicate TokenTransport_d / tokenTransport_m (X n J p v) in M :=
  ⟪∃ i ∈ n, ∃ a b B q r g, (∃ s ∈ X, kpair_sat_l(s,i,a)) ∧
    B ⊆ n ∧ (∀ j ∈ B, i ∈ j) ∧ kpair_sat_l(q,a,B) ∧ kpair_sat_l(p,i,q) ∧
    entry_sat_l(i,g,J) ∧ entry_sat_l(a,b,g) ∧ kpair_sat_l(r,b,B) ∧ kpair_sat_l(v,i,r)⟫

/-- A rowwise injection transports the actual literal numerator at
EVERY prefix. The tail subset B is retained literally. -/
theorem source_mass_transport {X Y n T U : M.Domain} (hw : M.IsOmega w) (hn : M.mem n w)
    (Xgrid : ∀ p, M.mem p X → ∃ i a, M.mem i w ∧ M.mem a w ∧ KPair_d M p i a)
    (avail : ∀ i, M.mem i w → ∃ g, DyadicRowInject_d pairs w X Y i g)
    (hT : SourceMass_d M X n T) (hU : SourceMass_d M Y n U) : M.CardinalLessOrEqual pairs T U := by
  obtain ⟨J,book⟩ := row_injection_book Z w avail
  have facts {i a s} (hi : M.mem i n) (sa : KPair_d M s i a) (sx : M.mem s X) :
      ∃ g R S, Entry_d M i g J ∧ DyadicSection_d M X w i R ∧ DyadicSection_d M Y w i S ∧
        M.IsSetInjectionFromTo pairs g R S ∧ M.mem a R ∧ (∀ h, Entry_d M i h J → h = g) := by
    obtain ⟨g,e,⟨R,S,hR,hS,inj⟩,uniq⟩ := book i ((hw.isOrdinal kp).transitive n hn i hi)
    obtain ⟨i',a',_,aw,code⟩ := Xgrid s sx
    have aw' := (kpair_injective_l M code sa).2 ▸ aw
    exact ⟨g,R,S,e,hR,hS,inj,(hR a).mpr ⟨aw',s,sx,sa⟩,uniq⟩
  obtainₛ F,fn,edge := ⟪p ∈ T ↦ v ∈ U | tokenTransport_sat_l(X,n,J,p,v)⟫ using pairs
  case total =>
    intro p hp
    obtain ⟨i,hi,a,B,q,⟨s,sx,sa⟩,bn,bl,aq,iq⟩ := (hT p).mp hp
    obtain ⟨g,R,S,ig,hR,hS,inj,ar,_⟩ := facts hi sa sx
    obtain_dep ⟨b,bs,ab⟩ := inj.1.2.2 a ar
    obtain_dep ⟨r,br⟩ := pairs.total b B
    obtain_dep ⟨v,iv⟩ := pairs.total i r
    exact ⟨v,i,hi,a,b,B,q,r,g,⟨s,sx,sa⟩,bn,bl,aq,iq,ig,ab,br,iv⟩
  case unique =>
    rintro p _ v v' ⟨i,hi,a,b,B,q,r,g,⟨s,sx,sa⟩,_,_,aq,iq,ig,ab,br,iv⟩
      ⟨i',_,a',b',B',q',r',g',_,_,_,aq',iq',ig',ab',br',iv'⟩
    obtain ⟨ei,eq⟩ := kpair_injective_l M iq iq'
    subst i'
    subst q'
    obtain ⟨ea,eB⟩ := kpair_injective_l M aq aq'
    subst a'
    subst B'
    obtain ⟨h,R,S,ih,_,_,inj,_,uniq⟩ := facts hi sa sx
    have eg := uniq g ig
    have eg' := uniq g' ig'
    subst g
    subst g'
    have eq := inj.1.1.2 a b b' ab ab'
    subst b'
    have eqr := kpair_unique_l M Z.1 br br'
    subst r'
    exact kpair_unique_l M Z.1 iv iv'
  case bound =>
    rintro p v _ ⟨i,hi,a,b,B,q,r,g,⟨s,sx,sa⟩,bn,bl,aq,iq,ig,ab,br,iv⟩
    obtain ⟨h,R,S,ih,_,hS,inj,_,uniq⟩ := facts hi sa sx
    have eg := uniq g ig
    subst g
    obtain ⟨_,t,ty,tb⟩ := (hS b).mp (inj.1.output_mem_of_pairMember ab)
    exact (hU v).mpr ⟨i,hi,b,B,r,⟨t,ty,tb⟩,bn,bl,br,iv⟩
  refine ⟨F,fn,?_⟩
  intro p p' v pv p'v
  obtain ⟨i,hi,a,b,B,q,r,g,⟨s,sx,sa⟩,_,_,aq,iq,ig,ab,br,iv⟩ := ((edge p v).mp pv).2
  obtain ⟨i',_,a',b',B',q',r',g',_,_,_,aq',iq',ig',ab',br',iv'⟩ := ((edge p' v).mp p'v).2
  obtain ⟨ei,er⟩ := kpair_injective_l M iv iv'
  subst i'
  subst r'
  obtain ⟨eb,eB⟩ := kpair_injective_l M br br'
  subst b'
  subst B'
  obtain ⟨h,R,S,ih,_,_,inj,_,uniq⟩ := facts hi sa sx
  have eg := uniq g ig
  have eg' := uniq g' ig'
  subst g
  subst g'
  have eq := inj.2 a a' b ab ab'
  subst a'
  have eqr := kpair_unique_l M Z.1 aq aq'
  subst q'
  exact kpair_unique_l M Z.1 iq iq'

end Formalizations.MeetingMADNegativeInner
