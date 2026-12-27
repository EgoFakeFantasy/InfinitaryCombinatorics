import Formalizations.MeetingMADNegativeInner.NativePacketTailTools
import Formalizations.MeetingMADNegativeInner.NativePacketSerialBranch

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketPathRanks_d / packetPathRanks_m (w A U K D T v s a n f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
    ∀ i ∈ n, i ∉ a → ∀ r, entry_sat_l(i,r,f) →
      ∃ u ∈ T, Formula.satisfies_isRestriction_iff(u,s,i) ∧ v ⊆ u ∧
        packetRank_sat_l(w,A,U,K,D,T,u,r)⟫

/- Exact finite suffix certificate: only ranks between the two
internal ordinal lengths are involved in the test. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketFiniteTailSmall_d / packetFiniteTailSmall_m (w A U K D T v s j) in M using I :=
  ⟪∃ a ∈ w, ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(v,a,D) ∧
    Formula.satisfies_isFunctionFromTo_iff(s,n,D) ∧ a ⊆ n ∧
    ∃ f, packetPathRanks_sat_l(w,A,U,K,D,T,v,s,a,n,f) ∧
      packetScaledTail_sat_l(w,f,j,a,n)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketUniformSmall_d / packetUniformSmall_m (w A U K D T v j) in M using I :=
  ⟪∀ s ∈ T, v ⊆ s → packetFiniteTailSmall_sat_l(w,A,U,K,D,T,v,s,j)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketBadExtend_d / packetBadExtend_m (w A U K D T j v s) in M using I :=
  ⟪v ⊆ s ∧ ¬ s ⊆ v ∧ ¬ packetFiniteTailSmall_sat_l(w,A,U,K,D,T,v,s,j)⟫

variable {w A U K D S T t j : M.Domain}

/-- Self-prefixes have no charged tail. This guarantees that a bad
extension is a genuine strict length increase. -/
theoremₛ packet_finite_self_small (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T) {v} (hv : M.mem v T) :
    PacketFiniteTailSmall_d pairs w A U K D T v v j := by
  obtain_dep ⟨a,ha,fv⟩ := (space v).mp (tree.1 v hv)
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨f,budget,_⟩ := zero_rank_sequence Z hw empty ho
  refine ⟨a,ha,a,ha,fv,fv,fun _ h => h,f,⟨budget.1,?_⟩,
    packet_scaled_self Z hw (f := f) (j := j) ha⟩
  intro i hi no
  exact (no hi).elim

/-- If every branch has finite total charge, some actual descendant
node has uniformly small remaining charge on every finite extension,
for any prescribed internal dyadic precision. The proof is a native
serial bad-extension construction and internal DC, not an external
topological or standardness argument. -/
theoremₛ packet_uniform_small_node (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t) (hj : M.mem j w) :
    ∃ v, M.mem v T ∧ M.MemberSubset t v ∧ PacketUniformSmall_d pairs w A U K D T v j := by
  classical
  apply Classical.byContradiction
  intro no
  obtainₛ X,cut := ⟪x ∈ T | t ⊆ x⟫
  obtainₛ E,graph,edge := ⟪v,s ∈ X | packetBadExtend_sat_l(w,A,U,K,D,T,j,v,s)⟫ using pairs
  have serial : ∀ v, M.mem v X → ∃ s, M.mem s X ∧ Entry_d M v s E := by
    intro v hv
    obtain ⟨vt,tv⟩ := (cut v).mp hv
    have bad : ¬ PacketUniformSmall_d pairs w A U K D T v j :=
      fun h => no ⟨v,vt,tv,h⟩
    obtain_dep ⟨s,hsbad⟩ := Classical.not_forall.mp bad
    obtain_dep ⟨st,nb⟩ := Classical.not_imp.mp hsbad
    obtain_dep ⟨vs,smallFalse⟩ := Classical.not_imp.mp nb
    have sx := (cut s).mpr ⟨st,fun p hp => vs p (tv p hp)⟩
    have strict : ¬M.MemberSubset s v := by
      intro sv
      have eq := Z.1.eq_of_same_members s v (fun x => ⟨sv x,vs x⟩)
      subst s
      exact smallFalse (packet_finite_self_small Z hw space tree.1 (A := A) (U := U) (K := K) (j := j) vt)
    exact ⟨s,sx,(edge v s).mpr ⟨hv,sx,vs,strict,smallFalse⟩⟩
  obtain_dep ⟨g,F,branch,ff,_,embed,long,steps⟩ := packet_branch_from_strict_serial Z hw space tree.1
    (X := X) (E := E) (fun x hx => ((cut x).mp hx).1)
    ((cut t).mpr ⟨tree.2.1,fun _ h => h⟩) serial
    (fun v s hv hs h => ⟨((edge v s).mp h).2.2.1,((edge v s).mp h).2.2.2.1⟩)
  obtain_dep ⟨f,budget,ranklaw⟩ := tree.2.2.2.2 g branch
  obtain_dep ⟨a,ha,tail⟩ := dyadic_tail_small Z hw budget hj
  obtain_dep ⟨v,m,av,hm,fv,am⟩ := long a ha
  obtain_dep ⟨a',succ,ha'⟩ := hw.1.2 a ha
  obtain_dep ⟨s,hs,a's⟩ := ff.2.2 a' ha'
  have vx := ff.output_mem_of_pairMember av
  have bad := ((edge v s).mp (steps a a' v s succ av a's)).2.2
  obtain ⟨vs,strict,badTail⟩ := bad
  obtain ⟨vt,tv⟩ := (cut v).mp vx
  obtain ⟨st,ts⟩ := (cut s).mp hs
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp (tree.1.1 s st)
  have mn := packet_domain_subset Z fv fs vs
  have mass : PacketScaledTail_d pairs w f j a n :=
    ⟨hn,tail n hn (fun p hp => mn p (am p hp))⟩
  have laterMass := packet_scaled_later_start Z hw budget.1 mass am
  apply badTail
  refine ⟨m,hm,n,hn,fv,fs,mn,f,⟨budget.1,?_⟩,laterMass⟩
  intro i hi noi r ir
  have ord := hw.isOrdinal kp
  have hiw := ord.transitive n hn i hi
  have mi : M.MemberSubset m i := by
    rcases ord.compare_eq_l Z.1 hm hiw with eq|lt|gt
    · exact eq ▸ (fun _ h => h)
    · exact (ord.mem hiw).transitive.memberSubset lt
    · exact (noi gt).elim
  have in' := (ord.mem hn).transitive.memberSubset hi
  obtain_dep ⟨u,ut,fu,rest,vu⟩ := packet_intermediate_prefix Z space tree.1 st hiw fv fs vs mi in'
  have restg := packet_restriction_extend Z fu fs branch.1 rest in' (embed a' s a's)
  exact ⟨u,ut,rest,vu,ranklaw i hiw u ut restg (fun p hp => vu p (tv p hp)) r ir⟩

end Formalizations.MeetingMADNegativeInner