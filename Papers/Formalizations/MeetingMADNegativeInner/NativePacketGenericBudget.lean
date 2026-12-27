import Formalizations.MeetingMADNegativeGlobal.NativeReceiptBudget

/-! Actual generic branches carry one fixed checked condition's bounded
rank table. The finite receipts are reflected into the quotient before
asserting a bound on its new branch; no ground-model branch absoluteness. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
open Formalizations.MeetingMADNegativeGlobal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))

variable {w A U K D S C R top : M.Domain}

/-- The budget of a specified uniform condition, including poison
or actor-specific conditions chosen by another dense family. -/
theorem packet_rank_budget_for_uniform {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    {T t : M.Domain} (tree : BudgetTree_d pairs w A U K D S T t)
    {o : M.Domain} (empty : ∀ x, ¬M.mem x o) (ho : M.mem o w)
    (uniform : PacketUniformSmall_d pairs w A U K D T t o)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (nat : N.IsOmega (e w))
    {g : N.Domain} (branch : PacketBranch_d (pairing nz) (e w) (e D) (e T) g) :
    ∃ L a, ∃ f : N.Domain, PacketRankTable_d pairs w A U K D T t L ∧
      M.mem a w ∧ M.IsSetFunctionFromTo pairs t a D ∧
      PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f ∧
      DyadicBudget_d (pairing nz) (e w) f := by
  obtain_dep ⟨L,table⟩ := packet_rank_table_exists Z hw tree
  obtain_dep ⟨a,ha,ft⟩ := (space t).mp (tree.1.1 t tree.2.1)
  obtain_dep ⟨f,map⟩ := packet_checked_rank_map Z nz table e inj full branch
  have zero := packet_rank_before_zero Z nz hw space tree table e inj full branch map empty ha ft
  exact ⟨L,a,f,table,ha,ft,map,final_budget_from_receipts Z nz e inj full hw nat empty ho ha map.1 zero
    (fun n hn an => packet_checked_small_receipt Z nz hw space arity tree uniform table e inj full branch map ha hn ft an)⟩

/-- A checked, generic-uniform condition supplies an actual single
branch budget in the extension. Its charge function agrees at every
node with this particular condition's genuine minimum-richness ranks. -/
theorem packet_generic_rank_budget {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (nat : N.IsOmega (e w))
    {g : N.Domain} (branches : ∀ p, G p → PacketBranch_d (pairing nz) (e w) (e D) (e p) g) :
    ∃ T t L a, ∃ f : N.Domain,
      G T ∧ BudgetTree_d pairs w A U K D S T t ∧
      PacketRankTable_d pairs w A U K D T t L ∧
      M.mem a w ∧ M.IsSetFunctionFromTo pairs t a D ∧
      PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f ∧
      DyadicBudget_d (pairing nz) (e w) f := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨T,t,L,a,f,hT,tree,_,table,ha,ft,map,zero,receipts⟩ :=
    packet_generic_uniform_rank_receipts Z nz hw space arity pos gen e inj full branches empty ho
  exact ⟨T,t,L,a,f,hT,tree,table,ha,ft,map,
    final_budget_from_receipts Z nz e inj full hw nat empty ho ha map.1 zero receipts⟩

/-- The branch, prescribed row arities, checked rank table and its
bounded charge are produced in the very forcing quotient with the
represented generic filter, not with a separately assumed sequence. -/
theorem packet_generic_budget_in_extension
    (hw : M.IsOmega w) (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (O : Cond_order_d M C R C) {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    {b} (hb : G b)
    (ez : (extension_l M zf C R C G).Models ZFC)
    (e : M.Domain → (extension_l M zf C R C G).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M C R C G s (e a))
    (full : ∀ a y, (extension_l M zf C R C G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e)
    (nat : (extension_l M zf C R C G).IsOmega (e w)) :
    ∃ g, (extension_l M zf C R C G).IsSetFunctionFromTo (pairing ez) g (e w) (e D) ∧
      (∀ p, G p → PacketBranch_d (pairing ez) (e w) (e D) (e p) g) ∧
      PacketArity_d (pairing ez) (e w) (e K) g ∧
      ∃ T t L a f, G T ∧ BudgetTree_d pairs w A U K D S T t ∧
        PacketRankTable_d pairs w A U K D T t L ∧
        M.mem a w ∧ M.IsSetFunctionFromTo pairs t a D ∧
        PacketBranchRankMap_d (pairing ez) (e w) (e T) (e L) g f ∧
        DyadicBudget_d (pairing ez) (e w) f := by
  obtain_dep ⟨g,fg,branches,row⟩ := packet_generic_in_extension Z hw free alphabet space pos O gen hb ez e chk full inj
  exact ⟨g,fg,branches,row,packet_generic_rank_budget Z ez hw space arity pos gen e inj full nat branches⟩

#print axioms packet_rank_budget_for_uniform
#print axioms packet_generic_rank_budget
#print axioms packet_generic_budget_in_extension
end Formalizations.MeetingMADNegativeInner
