import Formalizations.MeetingMADNegativeInner.NativePacketRankReceipt

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))

variable {w A U K D S C R top : M.Domain}

/-- Fix one actual generic condition having uniformly small
finite tails, and its own literal ground rank table. The final
rank sequence is zero before its trunk and its every later finite
prefix has a checked exact small-tail witness. No assertion about
new branches following an unverified ground condition is used. -/
theorem packet_generic_uniform_rank_receipts {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g : N.Domain} (branches : ∀ p, G p → PacketBranch_d (pairing nz) (e w) (e D) (e p) g)
    {o : M.Domain} (empty : ∀ x, ¬M.mem x o) (ho : M.mem o w) :
    ∃ T t L a, ∃ f : N.Domain,
      G T ∧ BudgetTree_d pairs w A U K D S T t ∧
      PacketUniformSmall_d pairs w A U K D T t o ∧ PacketRankTable_d pairs w A U K D T t L ∧
      M.mem a w ∧ M.IsSetFunctionFromTo pairs t a D ∧
      PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f ∧
      (∀ i, N.mem i (e a) → Entry_d N i (e o) f) ∧
      ∀ n, M.mem n w → M.MemberSubset a n →
        ∃ h, M.IsSetFunctionFromTo pairs h w w ∧ PacketScaledTail_d pairs w h o a n ∧
          ∀ i r, N.mem i (e n) → ¬N.mem i (e a) →
            (Entry_d N i r (e h) ↔ Entry_d N i r f) := by
  obtain_dep ⟨T,hT,t,tree,uniform⟩ := packet_uniform_small_dense Z hw space pos gen ho
  obtain_dep ⟨L,table⟩ := packet_rank_table_exists Z hw tree
  obtain_dep ⟨a,ha,ft⟩ := (space t).mp (tree.1.1 t tree.2.1)
  have branch := branches T hT
  obtain_dep ⟨f,map⟩ := packet_checked_rank_map Z nz table e inj full branch
  refine ⟨T,t,L,a,f,hT,tree,uniform,table,ha,ft,map,
    packet_rank_before_zero Z nz hw space tree table e inj full branch map empty ha ft,?_⟩
  intro n hn an
  exact packet_checked_small_receipt Z nz hw space arity tree uniform table e inj full branch map ha hn ft an

end Formalizations.MeetingMADNegativeInner