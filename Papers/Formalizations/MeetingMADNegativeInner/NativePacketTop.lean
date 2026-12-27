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

variable {w A U K D S T o : M.Domain}

theorem packet_valid_prefix (space : Fseq_space_d pairs w D S)
    {s x} (hs : M.mem s S) (h : PacketValidWord_d pairs w K D x)
    (sub : M.MemberSubset s x) : PacketValidWord_d pairs w K D s := by
  refine ⟨(space s).mp hs,?_⟩
  rintro i Q ⟨p,pair,hp⟩
  exact h.2 i Q ⟨p,pair,sub p hp⟩

theoremₛ packet_full_tree_exists (w K D S : M.Domain) :
    ∃ T, PacketFullTree_d pairs w K D S T := by
  obtainₛ T,law := ⟪s ∈ S | packetValidWord_sat_l(w,K,D,s)⟫ using pairs
  exact ⟨T,law⟩

theorem packet_full_tree (space : Fseq_space_d pairs w D S)
    (full : PacketFullTree_d pairs w K D S T) : Tree_d (M := M) S T := by
  refine ⟨fun x hx => ((full x).mp hx).1,?_⟩
  intro x hx s hs sub
  exact (full s).mpr ⟨hs,packet_valid_prefix Z space hs ((full x).mp hx).2 sub⟩

/-- At a valid node of length n, the full tree's successor row is
literally all packets on ω having the prescribed internal cardinal k. -/
theoremₛ packet_full_row (hw : M.IsOmega w)
    (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S) (full : PacketFullTree_d pairs w K D S T)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    {s n k R} (hs : M.mem s T) (hn : M.mem n w)
    (fn : M.IsSetFunctionFromTo pairs s n D) (nk : Entry_d M n k K)
    (row : PacketSuccRow_d pairs w D T s R) :
    ∀ Q, M.mem Q R ↔ M.MemberSubset Q w ∧ M.Equinumerous pairs k Q := by
  have hk := arity.output_mem_of_pairMember nk
  intro Q
  constructor
  · rintro hQ
    obtain ⟨qd,u,hu,end'⟩ := (row Q).mp hQ
    have nQ : Entry_d M n Q u := (Fseq_end_d.entries_l pairs Z.1 end' fn.2.1 n Q).mpr (.inr ⟨rfl,rfl⟩)
    obtain_dep ⟨k',nk',size⟩ := ((full u).mp hu).2.2 n Q nQ
    have same := arity.1.2 n k k' nk nk'
    exact ⟨((alphabet Q).mp qd).1,same.symm ▸ size⟩
  · rintro ⟨sub,size⟩
    obtain_dep ⟨g,bij⟩ := size.symm zf pairs
    have qd := (alphabet Q).mpr ⟨sub,k,hk,g,bij.1⟩
    obtain_dep ⟨m,u,hm,fu,end'⟩ := ZF.fseq_end_exists_l pairs zf hw hn fn qd
    have valid : PacketValidWord_d pairs w K D u := by
      refine ⟨⟨m,hm,fu⟩,?_⟩
      intro i B iB
      rcases (Fseq_end_d.entries_l pairs Z.1 end' fn.2.1 i B).mp iB with old | ⟨rfl,rfl⟩
      · exact ((full s).mp hs).2.2 i B old
      · exact ⟨k,nk,size⟩
    exact (row Q).mpr ⟨qd,u,(full u).mpr ⟨(space u).mpr ⟨m,hm,fu⟩,valid⟩,end'⟩

theoremₛ packet_full_zero_rank (hw : M.IsOmega w)
    (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S) (full : PacketFullTree_d pairs w K D S T)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (empty : ∀ x, ¬M.mem x o) (pos : ∀ n k, Entry_d M n k K → M.mem o k)
    (whole : M.mem w U) {s} (hs : M.mem s T) : PacketRank_d pairs w A U K D T s o := by
  obtain_dep ⟨n,hn,fn⟩ := ((full s).mp hs).2.1
  obtain_dep ⟨k,hk,nk⟩ := arity.2.2 n hn
  obtain_dep ⟨R,row⟩ := packet_succ_row_exists Z w D T s
  have law := packet_full_row Z hw alphabet space full arity hs hn fn nk row
  have rich := fullRow_rich_zero Z (A := A) hw hk empty (pos n k nk) whole
    (fun Q sub size => (law Q).mpr ⟨sub,size⟩)
  exact ⟨n,hn,fn,k,nk,R,row,⟨hk,fun Q hQ => (law Q).mp hQ⟩,
    rich,fun r hr _ => (empty r hr).elim⟩

/-- The full valid word tree is an actual zero-charge condition. -/
theoremₛ packet_full_budget_tree (hw : M.IsOmega w)
    (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S) (full : PacketFullTree_d pairs w K D S T)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (empty : ∀ x, ¬M.mem x o) (ho : M.mem o w)
    (pos : ∀ n k, Entry_d M n k K → M.mem o k)
    (whole : M.mem w U) : BudgetTree_d pairs w A U K D S T o := by
  have valid : PacketValidWord_d pairs w K D o := by
    refine ⟨⟨o,ho,ds_empty_fun_l pairs empty⟩,?_⟩
    rintro i Q ⟨p,_,hp⟩
    exact (empty p hp).elim
  have ot : M.mem o T := (full o).mpr ⟨(space o).mpr valid.1,valid⟩
  have rank (s : M.Domain) (hs : M.mem s T) := packet_full_zero_rank Z hw alphabet space full arity empty pos whole (A := A) hs
  refine ⟨packet_full_tree Z space full,ot,fun s hs => ⟨((full s).mp hs).2,
    Or.inr (fun x hx => (empty x hx).elim)⟩,fun s hs _ => ⟨o,rank s hs⟩,?_⟩
  intro g hg
  obtain_dep ⟨f,budget,zero⟩ := zero_rank_sequence Z hw empty ho
  refine ⟨f,budget,?_⟩
  intro n hn s hs rest os r nr
  exact (zero n r nr).symm ▸ rank s hs

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketPoset_d / packetPoset_m (w A U K D S C R top) in M using I :=
  ⟪packetFullTree_sat_l(w,K,D,S,top) ∧
    (∀ T, T ∈ C ↔ T ⊆ S ∧ weightedCondition_sat_l(w,A,U,K,D,S,T)) ∧
    (∀ v ∈ R, ∃ p q, kpair_sat_l(v,p,q)) ∧
    (∀ p q, entry_sat_l(p,q,R) ↔ p ∈ C ∧ q ∈ C ∧ p ⊆ q) ∧ top ∈ C⟫

/-- Construct the entire internally definable forcing carrier with
the literal reverse-inclusion order and genuine full zero-budget top. -/
theoremₛ packet_poset_exists (hw : M.IsOmega w)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (empty : ∀ x, ¬M.mem x o) (ho : M.mem o w)
    (pos : ∀ n k, Entry_d M n k K → M.mem o k)
    (whole : M.mem w U) :
    ∃ D S C R T, PacketAlphabet_d pairs w D ∧ Fseq_space_d pairs w D S ∧
      PacketPoset_d pairs w A U K D S C R T ∧ Cond_order_d M C R C ∧
      ∀ p, M.mem p C → Entry_d M p T R := by
  obtain_dep ⟨D,alphabet⟩ := packet_alphabet_exists Z hw
  obtain_dep ⟨S,space⟩ := ZF.fseq_space_exists_l pairs zf hw D
  obtain_dep ⟨T,full⟩ := packet_full_tree_exists Z w K D S
  have ht := packet_full_budget_tree Z hw alphabet space full arity empty ho pos whole (A := A)
  obtainₛ C,law := ⟪p ∈ 𝒫(S) | weightedCondition_sat_l(w,A,U,K,D,S,p)⟫ using pairs
  obtainₛ R,graph,edge := ⟪p,q ∈ C | p ⊆ q⟫ using pairs
  have mem : ∀ p, M.mem p C ↔ M.MemberSubset p S ∧ WeightedCondition_d pairs w A U K D S p := by
    intro p
    exact law p
  have top : M.mem T C := (mem T).mpr ⟨ht.1.1,o,ht⟩
  have order : Cond_order_d M C R C := by
    refine ⟨fun p hp => (edge p p).mpr ⟨hp,hp,fun _ h => h⟩,?_,?_⟩
    · intro p q r hp hq hr pq qr
      exact (edge p r).mpr ⟨hp,hr,fun x hx =>
        ((edge q r).mp qr).2.2 x (((edge p q).mp pq).2.2 x hx)⟩
    · intro p hp h
      exact (KP.mem_irrefl_d kp C ((edge p C).mp h).2.1).elim
  refine ⟨D,S,C,R,T,alphabet,space,⟨full,mem,graph.1,edge,top⟩,order,?_⟩
  intro p hp
  obtain_dep ⟨t,tree⟩ := ((mem p).mp hp).2
  exact (edge p T).mpr ⟨hp,top,fun x hx =>
    (full x).mpr ⟨tree.1.1 x hx,(tree.2.2.1 x hx).1⟩⟩

end Formalizations.MeetingMADNegativeInner