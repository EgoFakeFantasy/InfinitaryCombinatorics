import Formalizations.MeetingMADNegativeInner.NativePacketTree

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

variable {w A U K D S T T' t s r : M.Domain}

/-- Exact agreement on every actual one-letter child of the node
retains the same successor set, arity, and minimum rank. -/
theorem packet_rank_of_same_desc
    (h : PacketRank_d pairs w A U K D T s r)
    (same : ∀ a u, Fseq_end_d pairs w u s a → (M.mem u T ↔ M.mem u T')) :
    PacketRank_d pairs w A U K D T' s r := by
  obtain_dep ⟨n,hn,fs,k,nk,R,rr,row,min⟩ := h
  refine ⟨n,hn,fs,k,nk,R,?_,row,min⟩
  intro a
  rw [rr a]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨u,hu,end'⟩
    exact ⟨u,(same a u end').mp hu,end'⟩
  · rintro ⟨u,hu,end'⟩
    exact ⟨u,(same a u end').mpr hu,end'⟩

/-- Any literal same-rank thinning with a later actual trunk is
again a budget condition, using precisely the old branch bounds. -/
theorem budgetTree_same_rank
    (h : BudgetTree_d pairs w A U K D S T t)
    {v : M.Domain} (sub : M.MemberSubset T' T) (tree : Tree_d (M := M) S T')
    (hv : M.mem v T') (tv : M.MemberSubset t v)
    (comp : ∀ x, M.mem x T' → M.MemberSubset x v ∨ M.MemberSubset v x)
    (rank : ∀ x, M.mem x T' → M.MemberSubset v x →
      ∀ r, PacketRank_d pairs w A U K D T x r → PacketRank_d pairs w A U K D T' x r) :
    BudgetTree_d pairs w A U K D S T' v := by
  refine ⟨tree,hv,fun x hx => ⟨(h.2.2.1 x (sub x hx)).1,comp x hx⟩,?_,?_⟩
  · intro x hx vx
    obtain_dep ⟨r,hr⟩ := h.2.2.2.1 x (sub x hx) (fun y hy => vx y (tv y hy))
    exact ⟨r,rank x hx vx r hr⟩
  exact packetBudget_mono_same_rank Z h.2.2.2.2 sub tv rank

/-- Literal cone restriction at a node above the old trunk, preserving
the full descendant successor row (no new rank or budget premise). -/
theoremₛ packet_cone_above (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (h : BudgetTree_d pairs w A U K D S T t)
    (hs : M.mem s T) (ts : M.MemberSubset t s) :
    ∃ Q, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      ∀ x, M.mem x Q ↔ M.mem x T ∧ (M.MemberSubset x s ∨ M.MemberSubset s x) := by
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨Q,tree,sub,sq,law,child⟩ := native_prune_avoid Z hw space h.1
    (G := o) hs (empty s)
  have comp x hx := ((law x).mp hx).2.1
  have rank (x : M.Domain) (hx : M.mem x Q) (sx : M.MemberSubset s x) (r : M.Domain) (hr : PacketRank_d pairs w A U K D T x r) : PacketRank_d pairs w A U K D Q x r := by
    apply packet_rank_of_same_desc Z hr
    intro a u ext
    exact ⟨fun hu => (child x hx sx a u ext hu).mpr (empty u),sub u⟩
  refine ⟨Q,budgetTree_same_rank Z h sub tree sq ts comp rank,sub,?_⟩
  intro x
  refine ⟨fun hx => ⟨sub x hx,comp x hx⟩,fun hx => ?_⟩
  exact (law x).mpr ⟨hx.1,hx.2,fun y _ _ _ => empty y⟩

/-- Any node of a condition can be made comparable with every node
of a stronger actual condition, while keeping all post-trunk costs
unchanged. -/
theoremₛ packet_cone_at (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (h : BudgetTree_d pairs w A U K D S T t)
    (hs : M.mem s T) :
    ∃ Q v, BudgetTree_d pairs w A U K D S Q v ∧ M.MemberSubset Q T ∧
      M.MemberSubset s v ∧ ∀ x, M.mem x Q → M.MemberSubset x s ∨ M.MemberSubset s x := by
  rcases (h.2.2.1 s hs).2 with st | ts
  · obtain_dep ⟨Q,hQ,sub,law⟩ := packet_cone_above Z hw space h h.2.1 (fun _ x => x)
    refine ⟨Q,t,hQ,sub,st,?_⟩
    intro x hx
    rcases ((law x).mp hx).2 with xt | tx
    · exact native_prefix_compare Z hw space (h.1.1 x (sub x hx)) (h.1.1 s hs)
        (h.1.1 t h.2.1) xt st
    · exact Or.inr (fun y hy => tx y (st y hy))
  · obtain_dep ⟨Q,hQ,sub,law⟩ := packet_cone_above Z hw space h hs ts
    exact ⟨Q,s,hQ,sub,fun _ x => x,fun x hx => ((law x).mp hx).2⟩

end Formalizations.MeetingMADNegativeInner