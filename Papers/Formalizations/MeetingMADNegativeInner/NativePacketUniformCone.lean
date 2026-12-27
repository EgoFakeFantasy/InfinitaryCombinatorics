import Formalizations.MeetingMADNegativeInner.NativePacketUniformNode
import Formalizations.MeetingMADNegativeInner.NativePacketCone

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

variable {w A U K D S T t j : M.Domain}

/-- Literal cone transfer of the actual finite-tail certificates.
All relevant successor ranks are unchanged at retained nodes. -/
theoremₛ packet_uniform_small_cone (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t) (hj : M.mem j w) :
    ∃ Q v, BudgetTree_d pairs w A U K D S Q v ∧ M.MemberSubset Q T ∧
      PacketUniformSmall_d pairs w A U K D Q v j := by
  obtain_dep ⟨v,hv,tv,small⟩ := packet_uniform_small_node Z hw space tree hj
  obtain_dep ⟨Q,new,sub,cone⟩ := packet_cone_above Z hw space tree hv tv
  refine ⟨Q,v,new,sub,?_⟩
  intro s hs vs
  obtain_dep ⟨a,ha,n,hn,fv,fs,an,f,ranks,bound⟩ := small s (sub s hs) vs
  refine ⟨a,ha,n,hn,fv,fs,an,f,⟨ranks.1,?_⟩,bound⟩
  intro i hi no r ir
  obtain_dep ⟨u,ut,rest,vu,rank⟩ := ranks.2 i hi no r ir
  have uq := (cone u).mpr ⟨ut,Or.inr vu⟩
  have rank' := packet_rank_of_same_desc Z rank (fun a x end' => by
    refine ⟨fun hx => (cone x).mpr ⟨hx,Or.inr (fun p hp =>
      (Fseq_end_d.subset_l pairs end') p (vu p hp))⟩,sub x⟩)
  exact ⟨u,uq,rest,vu,rank'⟩

/-- If two finite function graphs have the same domain, a literal
inclusion is equality. -/
theorem packet_same_domain_sub {a u v}
    (fu : M.IsSetFunctionFromTo pairs u a D)
    (fv : M.IsSetFunctionFromTo pairs v a D)
    (uv : M.MemberSubset u v) : M.MemberSubset v u := by
  intro p hp
  obtain_dep ⟨i,x,pair⟩ := fv.1.1 p hp
  obtain_dep ⟨y,_,q,pq,hq⟩ := fu.2.2 i (fv.input_mem_of_pairMember ⟨p,pair,hp⟩)
  have eq := fv.1.2 i x y ⟨p,pair,hp⟩ ⟨q,pq,uv q hq⟩
  subst y
  exact ((pairs).unique pair pq).symm ▸ hq

/-- Every actual infinite branch of a tree includes its actual
trunk, even if membership is not assumed externally. -/
theorem packet_trunk_sub_branch (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t) {g}
    (branch : PacketBranch_d pairs w D T g) :
    M.MemberSubset t g := by
  obtain_dep ⟨a,ha,ft⟩ := (space t).mp (tree.1.1 t tree.2.1)
  obtain_dep ⟨v,hv,rest⟩ := branch.2 a ha
  have inc := (hw.isOrdinal kp).transitive.memberSubset ha
  have fv := rest.isSetFunctionFromTo branch.1 inc
  have vg := packet_restriction_subset Z rest branch.1 inc
  have tv : M.MemberSubset t v := by
    rcases (tree.2.2.1 v hv).2 with vt | tv
    · exact packet_same_domain_sub Z fv ft vt
    · exact tv
  exact fun p hp => vg p (tv p hp)

/-- The finite uniform receipts imply the same precise tail bound
for the globally chosen branch rank sequence, by actual minimum-rank
uniqueness. This is the directly usable fusion interface. -/
theorem packet_uniform_branch_small (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (tree : BudgetTree_d pairs w A U K D S T t)
    (small : PacketUniformSmall_d pairs w A U K D T t j) :
    ∃ a, M.mem a w ∧ M.IsSetFunctionFromTo pairs t a D ∧
      ∀ g, PacketBranch_d pairs w D T g →
        ∃ f, DyadicBudget_d pairs w f ∧
          (∀ n, M.mem n w → ∀ s, M.mem s T → M.IsRestrictionOf pairs s g n →
            M.MemberSubset t s → ∀ r, Entry_d M n r f → PacketRank_d pairs w A U K D T s r) ∧
          DyadicTailSmall_d pairs w f j a := by
  obtain_dep ⟨a,ha,ft⟩ := (space t).mp (tree.1.1 t tree.2.1)
  refine ⟨a,ha,ft,?_⟩
  intro g branch
  have tg := packet_trunk_sub_branch Z hw space tree branch
  obtain_dep ⟨f,budget,law⟩ := tree.2.2.2.2 g branch
  refine ⟨f,budget,law,?_⟩
  intro n hn an
  have ord := hw.isOrdinal kp
  have nw := ord.transitive.memberSubset hn
  obtain_dep ⟨s,hs,restg⟩ := branch.2 n hn
  have fs := restg.isSetFunctionFromTo branch.1 nw
  have ts : M.MemberSubset t s := by
    intro p hp
    obtain_dep ⟨i,x,pair⟩ := ft.1.1 p hp
    have hin := an i (ft.input_mem_of_pairMember ⟨p,pair,hp⟩)
    obtain_dep ⟨q,pq,hq⟩ := (restg.2 i x).mpr ⟨hin,p,pair,tg p hp⟩
    exact ((pairs).unique pair pq).symm ▸ hq
  obtain_dep ⟨a',ha',n',hn',ft',fs',an',f',ranks,bound⟩ := small s hs ts
  have e := Z.1.eq_of_same_members a a' (fun x => (ft.2.1 x).trans (ft'.2.1 x).symm)
  subst a'
  have e := Z.1.eq_of_same_members n n' (fun x => (fs.2.1 x).trans (fs'.2.1 x).symm)
  subst n'
  have agree i r (hi : M.mem i n) (noi : ¬M.mem i a) (ir : Entry_d M i r f) :
      Entry_d M i r f' := by
    have hiw := ord.transitive n hn i hi
    obtain_dep ⟨r',hr',ir'⟩ := ranks.1.2.2 i hiw
    obtain_dep ⟨u,ut,rest,tu,rank⟩ := ranks.2 i hi noi r' ir'
    have in' := (ord.mem hn).transitive.memberSubset hi
    have fu := rest.isSetFunctionFromTo fs in'
    have sg := packet_restriction_subset Z restg branch.1 nw
    have ug := packet_restriction_extend Z fu fs branch.1 rest in' sg
    have eq := packet_rank_unique Z hw arity (law i hiw u ut ug tu r ir) rank
    exact eq.symm ▸ ir'
  exact (packet_scaled_agree Z hw budget.1 bound agree).2

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketUniformCondition_d / packetUniformCondition_m (w A U K D S T j) in M using I :=
  ⟪∃ t, budgetTree_sat_l(w,A,U,K,D,S,T,t) ∧
    packetUniformSmall_sat_l(w,A,U,K,D,T,t,j)⟫

variable {C R top : M.Domain}

/-- Internal dense set of conditions with the specified uniformly
small tail. It is met by the true generic filter, not by a choice
of arbitrary new branches. -/
theoremₛ packet_uniform_small_dense (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G) (hj : M.mem j w) :
    ∃ T, G T ∧ PacketUniformCondition_d pairs w A U K D S T j := by
  let ρ := (((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push j
  let φ : UnarySchema 7 := {
    code := closedₛ packetUniformCondition_m (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1) }
  have read T : φ.denote ρ T ↔ PacketUniformCondition_d pairs w A U K D S T j :=
    readₛ packetUniformCondition_sat_l pairs Z.1 (ρ.push T)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)
  suffices h : ∃ T, G T ∧ φ.denote ρ T from by
    obtain_dep ⟨T,hT,h⟩ := h
    exact ⟨T,hT,(read T).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro T hT
  obtain_dep ⟨t,tree⟩ := ((pos.2.1 T).mp hT).2
  obtain_dep ⟨Q,v,new,sub,small⟩ := packet_uniform_small_cone Z hw space tree hj
  have qC := (pos.2.1 Q).mpr ⟨new.1.1,v,new⟩
  exact ⟨Q,qC,(pos.2.2.2.1 Q T).mpr ⟨qC,hT,sub⟩,(read Q).mpr ⟨v,new,small⟩⟩

end Formalizations.MeetingMADNegativeInner