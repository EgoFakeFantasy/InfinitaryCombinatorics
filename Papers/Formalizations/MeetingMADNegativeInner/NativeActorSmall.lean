import Formalizations.MeetingMADNegativeInner.NativeActorTransfer

/-! One ordinary old member at a time has summable preimage in the
actual generic grid. This does not assert one uniform charge for
all old members (and that false strengthening is not needed). -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))

variable {w A U K D S C R top : M.Domain}

/-- Complete old-actor summable certificate for the actual weighted
packet generic and the final ordered grid map. -/
theorem packet_generic_old_actor_small {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (sel : NativeSelective pairs w A U)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (nat : N.IsOmega (e w))
    {g W F : N.Domain} (branches : ∀ p, G p → PacketBranch_d (pairing nz) (e w) (e D) (e p) g)
    (grid : DyadicGrid_d (pairing nz) (e w) (e K) W)
    (rowmap : ∀ n k Q, Entry_d N n k (e K) → Entry_d N n Q g →
        ∃ h, N.IsSetBijectionFromTo (pairing nz) h k Q ∧
          (∀ i j x y, N.mem i j → Entry_d N i x h → Entry_d N j y h → N.mem x y) ∧
          ∀ a x p, KPair_d N p n a → (Entry_d N a x h ↔ Entry_d N p x F))
    {a : M.Domain} (ha : M.mem a A) :
    DyadicPreimageSmall_d (pairing nz) (e w) (e K) W F (e a) := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨T,gT,t,tree,uniform,bound⟩ :=
    actor_uniform_condition_dense Z hw space arity sel ha pos gen ho
  have branch := branches T gT
  obtain_dep ⟨L,l,f,table,hl,ft,map,bf⟩ :=
    packet_rank_budget_for_uniform Z nz hw space arity tree empty ho uniform e inj full nat branch
  obtain_dep ⟨Y,pre⟩ := dyadic_preimage_exists nz W F (e a)
  obtain_dep ⟨o',empty',ho'⟩ := nat.1.1
  obtain_dep ⟨z,bz,_⟩ := zero_rank_sequence nz nat empty' ho'
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  refine ⟨Y,pre,dyadic_small_of_eventually_row_split nz nat grid
    (fun p hp => ((pre p).mp hp).1) bf bz (mem.mpr hl) ?_⟩
  intro i hi late k r r' ik ir ir'
  obtain_dep ⟨Q,hQ,iQ⟩ := branch.1.2.2 i hi
  obtain_dep ⟨h,hb,_,law⟩ := rowmap i k Q ik iQ
  have overlap := packet_checked_actor_overlap Z nz hw space tree bound table hl ft e inj full branch map hi late iQ ir
  obtain_dep ⟨V,vLaw,small⟩ := actor_grid_section_bound nz grid ik hb law pre overlap
  exact ⟨V,V,o',vLaw,fun x => ⟨Or.inl,fun h => h.elim id (fun hx => (empty' x hx).elim)⟩,
    small,CantorMass.inc nz (fun x hx => (empty' x hx).elim)⟩

#print axioms packet_generic_old_actor_small
end Formalizations.MeetingMADNegativeInner
