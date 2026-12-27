import Formalizations.MeetingMADNegativeInner.DyadicIdealClosure
import Formalizations.MeetingMADNegativeInner.NativeDyadicTail

/-! Prefix count-density convergence for the fixed dyadic summable grid.
The result uses cardinal products and actual token injections rather than
external arithmetic on standard natural numbers. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate GridPrefixTail_d / gridPrefixTail_m (X a n R) in M :=
  ⟪∀ p, p ∈ R ↔ p ∈ X ∧ prefixToken_sat_l(n,p) ∧ ¬prefixToken_sat_l(a,p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicPrefixTailNull_d / dyadicPrefixTailNull_m (w X) in M using I :=
  ⟪∀ m ∈ w, ∃ a ∈ w, ∀ n ∈ w, a ⊆ n →
    ∃ R P T, gridPrefixTail_sat_l(X,a,n,R) ∧
      Formula.satisfies_isPowerSet_iff(P,n) ∧
      Formula.satisfies_isCartesianProduct_iff(T,m,R) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(T,P)⟫

variable (M : Structure.{u}) in
set_predicate PointRankToken_d / pointRankToken_m (J o p v) in M :=
  ⟪∃ i a b g q, kpair_sat_l(p,i,a) ∧ entry_sat_l(i,g,J) ∧
    entry_sat_l(a,b,g) ∧ kpair_sat_l(q,b,o) ∧ kpair_sat_l(v,i,q)⟫

include Z in
theorem prefix_tail_exists (X a n : M.Domain) : ∃ R, GridPrefixTail_d M X a n R := by
  obtainₛ R,law := ⟪p ∈ X | prefixToken_sat_l(n,p) ∧ ¬prefixToken_sat_l(a,p)⟫
  exact ⟨R,law⟩

/-- Every finite multiplier embeds into its own power set. -/
theorem singleton_power_bound {m J : M.Domain} (power : M.IsPowerSetOf J m) :
    M.CardinalLessOrEqual pairs m J := by
  obtainₛ F,fn,edge := ⟪i ∈ m ↦ s ∈ J | ∀ x, x ∈ s ↔ x = i⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨s,hs⟩ := KP.exists_singleton kp i
    exact ⟨s,hs⟩
  case unique =>
    intro i hi p q hp hq
    exact Z.1.eq_of_same_members p q (fun x => (hp x).trans (hq x).symm)
  case bound =>
    intro i s hi hs
    exact (power s).mpr (fun x hx => ((hs x).mp hx).symm ▸ hi)
  refine ⟨F,fn,?_⟩
  intro i i' s hi hi'
  exact (((edge i' s).mp hi').2 i).mp ((((edge i s).mp hi).2 i).mpr rfl)

/-- The actual finite collection of physical grid points in [a,n)
injects into the rank tail token set, using only one literal row injection
book and the empty subset of n. -/
theorem physical_prefix_into_rank_tail {w K W X f a n D T : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W)
    (bound : DyadicCountBound_d pairs w K X f)
    (hn : M.mem n w) (code : DyadicTailCode_d M f a n T)
    (cut : GridPrefixTail_d M X a n D) :
    M.CardinalLessOrEqual pairs D T := by
  obtain ⟨fn,counts⟩ := bound
  obtain ⟨Y,gY⟩ := rank_grid_exists Z w hw fn
  have avail i (hi : M.mem i w) : ∃ g, DyadicRowInject_d pairs w X Y i g := by
    obtain_dep ⟨k,_,ik⟩ := grid.1.2.2 i hi
    obtain_dep ⟨r,_,ir⟩ := fn.2.2 i hi
    obtain ⟨R,hR,g,inj⟩ := counts i k r ik ir
    exact ⟨g,R,r,(source_section_unclipped Z hw grid.1 grid.2.2 sub ik).mp hR,
      rank_grid_section Z w hw fn gY ir,inj⟩
  obtain ⟨J,book⟩ := row_injection_book Z w avail
  obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
  have facts {p i c} (hp : M.mem p D) (pair : KPair_d M p i c) :
      M.mem i n ∧ ¬M.mem i a ∧ ∃ g R r, Entry_d M i g J ∧
      M.IsSetInjectionFromTo pairs g R r ∧ M.mem c R ∧ Entry_d M i r f ∧
      (∀ h, Entry_d M i h J → h = g) := by
    obtain ⟨xp,⟨j,jn,q,code₁⟩,notpre⟩ := (cut p).mp hp
    obtain ⟨eqi,_⟩ := kpair_injective_l M pair code₁
    subst j
    have ia : ¬M.mem i a := fun hi => notpre ⟨i,hi,c,pair⟩
    have iw := (hw.isOrdinal kp).transitive n hn i jn
    obtain ⟨g,eg,⟨R,S,hR,hS,inj⟩,unique⟩ := book i iw
    obtain_dep ⟨r,_,ir⟩ := fn.2.2 i iw
    have same : S = r := Z.1.eq_of_same_members S r
      (fun x => (hS x).trans ((rank_grid_section Z w hw fn gY ir) x).symm)
    subst S
    obtain ⟨i',c',_,cw,code₂⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (sub p xp)
    have cw' := (kpair_injective_l M code₂ pair).2 ▸ cw
    exact ⟨jn,ia,g,R,r,eg,inj,(hR c).mpr ⟨cw',p,xp,pair⟩,ir,unique⟩
  obtainₛ F,fnF,edge := ⟪p ∈ D ↦ v ∈ T | pointRankToken_sat_l(J,o,p,v)⟫ using pairs
  case total =>
    intro p hp
    obtain ⟨i,c,_,_,pair⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (sub p ((cut p).mp hp).1)
    obtain ⟨_,_,g,R,r,eg,inj,cr,_,_⟩ := facts hp pair
    obtain_dep ⟨b,br,cb⟩ := inj.1.2.2 c cr
    obtain_dep ⟨q,bq⟩ := pairs.total b o
    obtain_dep ⟨v,iv⟩ := pairs.total i q
    exact ⟨v,i,c,b,g,q,pair,eg,cb,bq,iv⟩
  case unique =>
    rintro p hp v v' ⟨i,c,b,g,q,pc,eg,cb,bq,iv⟩ ⟨i',c',b',g',q',pc',eg',cb',bq',iv'⟩
    obtain ⟨ei,ec⟩ := kpair_injective_l M pc pc'
    subst i'
    subst c'
    obtain ⟨_,_,G,R,r,_,inj,_,_,uniq⟩ := facts hp pc
    have same := uniq g eg
    have same' := uniq g' eg'
    subst g
    subst g'
    have eq := inj.1.1.2 c b b' cb cb'
    subst b'
    have eq := kpair_unique_l M Z.1 bq bq'
    subst q'
    exact kpair_unique_l M Z.1 iv iv'
  case bound =>
    rintro p v hp ⟨i,c,b,g,q,pc,eg,cb,bq,iv⟩
    obtain ⟨hi,ia,G,R,r,_,inj,_,ir,uniq⟩ := facts hp pc
    have eq := uniq g eg
    subst g
    have br := inj.1.output_mem_of_pairMember cb
    apply (code v).mpr
    refine ⟨⟨i,hi,r,b,o,q,ir,br,fun x hx => (empty x hx).elim,
      fun x hx => (empty x hx).elim,bq,iv⟩,?_⟩
    rintro ⟨i',hi',q',iv'⟩
    exact ia ((kpair_injective_l M iv iv').1.symm ▸ hi')
  refine ⟨F,fnF,?_⟩
  intro p p' v pv p'v
  obtain ⟨i,c,b,g,q,pc,eg,cb,bq,iv⟩ := ((edge p v).mp pv).2
  obtain ⟨i',c',b',g',q',pc',eg',cb',bq',iv'⟩ := ((edge p' v).mp p'v).2
  obtain ⟨ei,eq⟩ := kpair_injective_l M iv iv'
  subst i'
  subst q'
  have eb := (kpair_injective_l M bq bq').1
  subst b'
  obtain ⟨_,_,G,R,r,_,inj,_,_,uniq⟩ := facts (fnF.input_mem_of_pairMember pv) pc
  have same := uniq g eg
  have same' := uniq g' eg'
  subst g
  subst g'
  have ec := inj.2 c c' b cb cb'
  subst c'
  exact kpair_unique_l M Z.1 pc pc'

/-- A dyadic-small set has uniformly small relative prefix counts after
dropping a finite initial block. This is a statement in the actual model. -/
theorem dyadic_small_prefix_tail_null {w K W X : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (small : DyadicSmall_d pairs w K W X) :
    DyadicPrefixTailNull_d pairs w X := by
  obtain ⟨xW,f,budget,bound⟩ := small
  intro m hm
  obtain_dep ⟨a,ha,tail⟩ := dyadic_tail_small Z hw budget hm
  refine ⟨a,ha,?_⟩
  intro n hn an
  obtain_dep ⟨T,P,J,H,code,power,powJ,prod,le⟩ := tail n hn an
  obtain_dep ⟨R,cut⟩ := prefix_tail_exists Z X a n
  have leR := physical_prefix_into_rank_tail Z hw grid xW bound hn code cut
  obtain_dep ⟨U,prodU⟩ := ZF.exists_cartesianProduct zf pairs m R
  exact ⟨R,P,U,cut,power,prodU,CantorMass.trans Z
    (CantorMass.product Z prodU prod (singleton_power_bound Z powJ) leR) le⟩

#print axioms singleton_power_bound
#print axioms physical_prefix_into_rank_tail
#print axioms dyadic_small_prefix_tail_null

end Formalizations.MeetingMADNegativeInner
