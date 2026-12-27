import Formalizations.MeetingMADNegativeInner.NativePacketRankTable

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

variable {w A U K D S T t L j : M.Domain}

/-- Read a checked rank table along the actual branch in the target
model, with its own natural-number domain and actual restrictions. -/
theorem packet_checked_rank_map {N : Structure.{u}} (nz : N.Models ZFC)
    (table : PacketRankTable_d pairs w A U K D T t L)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g} (branch : PacketBranch_d (pairing nz) (e w) (e D) (e T) g) :
    ∃ f, PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f :=
  packet_branch_rank_map nz branch (image_function_l e inj full table.1)

include Z in
/-- Every finite prefix of a branch in a checked tree comes from
an actual ground node of exactly that internal finite length. -/
theorem packet_checked_prefix {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g} (branch : PacketBranch_d (pairing nz) (e w) (e D) (e T) g)
    {n} (hn : M.mem n w) :
    ∃ s, M.mem s T ∧ M.IsSetFunctionFromTo pairs s n D ∧
      N.IsRestrictionOf (pairing nz) (e s) g (e n) := by
  obtain_dep ⟨s,hs,rest⟩ := branch.2 (e n) ((full w _).mpr ⟨n,hn,rfl⟩)
  obtain ⟨s₀,hs₀,rfl⟩ := (full T s).mp hs
  obtain_dep ⟨m,hm,fs⟩ := (space s₀).mp (tree.1 s₀ hs₀)
  have inc := (subset_iff e inj full).mpr ((hw.isOrdinal kp).transitive.memberSubset hn)
  have fn := rest.isSetFunctionFromTo branch.1 inc
  have fm : N.IsSetFunctionFromTo (pairing nz) (e s₀) (e m) (e D) :=
    image_function_l e inj full fs
  have eq := nz.1.eq_of_same_members (e m) (e n) (fun i => (fm.2.1 i).trans (fn.2.1 i).symm)
  exact ⟨s₀,hs₀,inj eq ▸ fs,rest⟩

/-- At every actual finite length after the trunk the checked
prefix's finite-tail receipt matches the final branch rank sequence,
in both directions on the relevant interval. -/
theorem packet_checked_small_receipt {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (tree : BudgetTree_d pairs w A U K D S T t) (uniform : PacketUniformSmall_d pairs w A U K D T t j)
    (table : PacketRankTable_d pairs w A U K D T t L)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g f : N.Domain} (branch : PacketBranch_d (pairing nz) (e w) (e D) (e T) g)
    (map : PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f)
    {a n : M.Domain} (_ha : M.mem a w) (hn : M.mem n w)
    (ft : M.IsSetFunctionFromTo pairs t a D) (an : M.MemberSubset a n) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧ PacketScaledTail_d pairs w h j a n ∧
      ∀ i r, N.mem i (e n) → ¬N.mem i (e a) →
        (Entry_d N i r (e h) ↔ Entry_d N i r f) := by
  obtain_dep ⟨s,hs,fs,restg⟩ := packet_checked_prefix Z nz hw space tree.1 e inj full branch hn
  have ts : M.MemberSubset t s := by
    rcases (tree.2.2.1 s hs).2 with st | ts
    · have na := packet_domain_subset Z fs ft st
      have eq := Z.1.eq_of_same_members n a (fun i => ⟨na i,an i⟩)
      subst n
      exact packet_same_domain_sub Z fs ft st
    · exact ts
  obtain_dep ⟨a',ha',n',hn',ft',fs',an',h,ranks,bound⟩ := uniform s hs ts
  have eq := Z.1.eq_of_same_members a a' (fun i => (ft.2.1 i).trans (ft'.2.1 i).symm)
  subst a'
  have eq := Z.1.eq_of_same_members n n' (fun i => (fs.2.1 i).trans (fs'.2.1 i).symm)
  subst n'
  have ff : N.IsSetFunctionFromTo (pairing nz) (e h) (e w) (e w) :=
    image_function_l e inj full ranks.1
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  refine ⟨h,ranks.1,bound,?_⟩
  intro i r hi no
  obtain ⟨i₀,hi₀,rfl⟩ := (full n i).mp hi
  have noi : ¬ M.mem i₀ a := fun h => no (mem.mpr h)
  have hiw := (hw.isOrdinal kp).transitive n hn i₀ hi₀
  have matchForward : ∀ r, Entry_d N (e i₀) r (e h) → Entry_d N (e i₀) r f := by
    intro r ir
    obtain ⟨r₀,hr₀,rfl⟩ := (full w r).mp (ff.output_mem_of_pairMember ir)
    exact packet_checked_finite_rank_match Z nz hw arity table e inj full map hs hn fs restg ranks
      i₀ r₀ hi₀ noi ((edge i₀ r₀ h).mpr ir)
  refine ⟨matchForward r,?_⟩
  intro ir
  obtain_dep ⟨r',hr',ir'⟩ := ff.2.2 (e i₀) (mem.mpr hiw)
  exact (map.1.1.2 _ _ _ ir (matchForward r' ir')).symm ▸ ir'

/-- Entries of the actual final branch charge function before the
trunk are zero, from the literal checked rank table. -/
theorem packet_rank_before_zero {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t) (table : PacketRankTable_d pairs w A U K D T t L)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g f : N.Domain} (branch : PacketBranch_d (pairing nz) (e w) (e D) (e T) g)
    (map : PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f)
    {o a : M.Domain} (empty : ∀ x, ¬M.mem x o)
    (ha : M.mem a w) (ft : M.IsSetFunctionFromTo pairs t a D) :
    ∀ i, N.mem i (e a) → Entry_d N i (e o) f := by
  intro i hi
  obtain ⟨i₀,hi₀,rfl⟩ := (full a i).mp hi
  have hiw := (hw.isOrdinal kp).transitive a ha i₀ hi₀
  obtain_dep ⟨s,hs,fs,restg⟩ := packet_checked_prefix Z nz hw space tree.1 e inj full branch hiw
  have notts : ¬ M.MemberSubset t s := fun ts =>
    KP.mem_irrefl_d kp i₀ (packet_domain_subset Z ft fs ts i₀ hi₀)
  obtain_dep ⟨r,hr,sr⟩ := table.1.2.2 s hs
  have re : r = o := by
    rcases table.2 s r sr with yes | no
    · exact (notts yes.1).elim
    · exact Z.1.eq_of_same_members r o (fun x => ⟨fun h => (no.2 x h).elim,fun h => (empty x h).elim⟩)
  subst r
  have fl : N.IsSetFunctionFromTo (pairing nz) (e L) (e T) (e w) :=
    image_function_l e inj full table.1
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  obtain_dep ⟨x,hx,ix⟩ := map.1.2.2 (e i₀) (mem.mpr hiw)
  have sx := map.2 (e i₀) (mem.mpr hiw) (e s) (mem.mpr hs) restg x ix
  exact (fl.1.2 _ _ _ sx ((edge s o L).mp sr)) ▸ ix

end Formalizations.MeetingMADNegativeInner