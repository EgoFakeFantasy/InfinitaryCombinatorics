import Formalizations.MeetingMADNegativeInner.NativePacketUniformCone
import Formalizations.MeetingMADNegativeInner.NativePacketArity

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
set_predicate PacketNodeCharge_d / packetNodeCharge_m (w A U K D T t s r) in M using I :=
  ⟪(t ⊆ s ∧ packetRank_sat_l(w,A,U,K,D,T,s,r)) ∨
    (¬ t ⊆ s ∧ Formula.satisfies_isEmpty_iff(r))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketRankTable_d / packetRankTable_m (w A U K D T t L) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(L,T,w) ∧
    ∀ s r, entry_sat_l(s,r,L) → packetNodeCharge_sat_l(w,A,U,K,D,T,t,s,r)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketRankRead_d / packetRankRead_m (T L g n r) in M using I :=
  ⟪∃ s ∈ T, Formula.satisfies_isRestriction_iff(s,g,n) ∧ entry_sat_l(s,r,L)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketBranchRankMap_d / packetBranchRankMap_m (w T L g f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
    ∀ n ∈ w, ∀ s ∈ T, Formula.satisfies_isRestriction_iff(s,g,n) →
      ∀ r, entry_sat_l(n,r,f) → entry_sat_l(s,r,L)⟫

variable {w A U K D S T t : M.Domain}

/-- The actual ground minimum ranks form one internal function on
all nodes; its entries before the trunk are zero. This table is
fixed before the branch is generic. -/
theoremₛ packet_rank_table_exists (hw : M.IsOmega w)
    (tree : BudgetTree_d pairs w A U K D S T t) :
    ∃ L, PacketRankTable_d pairs w A U K D T t L := by
  let ρ := (((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push T).push t
  let φ : BinarySchema 7 := {
    code := closedₛ packetNodeCharge_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read s r : φ.denote ρ s r ↔ PacketNodeCharge_d pairs w A U K D T t s r :=
    readₛ packetNodeCharge_sat_l pairs Z.1 ((ρ.push s).push r)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨L,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := T) (Y := w) (by
    intro s hs
    by_cases ts : M.MemberSubset t s
    · obtain_dep ⟨r,rank⟩ := tree.2.2.2.1 s hs ts
      have hrank := rank
      obtain_dep ⟨n,hn,fs,k,nk,R,rr,row,min⟩ := rank
      have rw := (hw.isOrdinal kp).transitive k min.1.1 r min.1.2.1
      exact ⟨r,rw,(read s r).mpr (Or.inl ⟨ts,hrank⟩)⟩
    · obtain_dep ⟨o,empty,ho⟩ := hw.1.1
      exact ⟨o,ho,(read s o).mpr (Or.inr ⟨ts,empty⟩)⟩)
  exact ⟨L,fn,fun s r sr => (read s r).mp (law s r sr)⟩

/-- Read the checked rank table along an arbitrary ACTUAL branch
in the present model. No assumption that the branch belongs to the
ground is needed for this internal construction. -/
theoremₛ packet_branch_rank_map {g L}
    (branch : PacketBranch_d pairs w D T g)
    (table : M.IsSetFunctionFromTo pairs L T w) :
    ∃ f, PacketBranchRankMap_d pairs w T L g f := by
  let ρ := ((((Definable.nilEnv T).push T).push L).push g)
  let φ : BinarySchema 3 := {code := closedₛ packetRankRead_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read n r : φ.denote ρ n r ↔ PacketRankRead_d pairs T L g n r :=
    readₛ packetRankRead_sat_l pairs Z.1 ((ρ.push n).push r)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain_dep ⟨s,hs,rest⟩ := branch.2 n hn
    obtain_dep ⟨r,hr,sr⟩ := table.2.2 s hs
    exact ⟨r,hr,(read n r).mpr ⟨s,hs,rest,sr⟩⟩)
  refine ⟨f,fn,?_⟩
  intro n hn s hs rest r nr
  obtain_dep ⟨v,hv,rest',vr⟩ := (read n r).mp (law n r nr)
  exact (rest'.eq Z.1 rest) ▸ vr

/-- Exact transport of a literal ground restriction. The only
new objects in the target are the possible branch and its rank
sequence, not the checked finite restrictions themselves. -/
theorem packet_image_ground_restriction {N : Structure.{u}} (nz : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {u s i n : M.Domain}
    (fs : M.IsSetFunctionFromTo pairs s n D)
    (rest : M.IsRestrictionOf pairs u s i) (inc : M.MemberSubset i n) :
    N.IsRestrictionOf (pairing nz) (e u) (e s) (e i) := by
  have fu := rest.isSetFunctionFromTo fs inc
  have eu : N.IsSetFunctionFromTo (pairing nz) (e u) (e i) (e D) :=
    image_function_l e inj full fu
  have es : N.IsSetFunctionFromTo (pairing nz) (e s) (e n) (e D) :=
    image_function_l e inj full fs
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  refine ⟨eu.1.1,?_⟩
  intro a x
  constructor
  · intro ax
    have ha := eu.input_mem_of_pairMember ax
    obtain ⟨b,hb,rfl⟩ := (full i a).mp ha
    obtain ⟨y,hy,rfl⟩ := (full D x).mp (eu.output_mem_of_pairMember ax)
    exact ⟨ha,(edge b y s).mp ((rest.2 b y).mp ((edge b y u).mpr ax)).2⟩
  · rintro ⟨ha,ax⟩
    obtain ⟨b,hb,rfl⟩ := (full i a).mp ha
    obtain ⟨y,hy,rfl⟩ := (full D x).mp (es.output_mem_of_pairMember ax)
    exact (edge b y u).mp ((rest.2 b y).mpr ⟨hb,(edge b y s).mpr ax⟩)

/-- A prefix restriction of a prefix is an actual restriction of
the last branch whenever the smaller domain is included. -/
theorem packet_restriction_trans {u s g i n}
    (small : M.IsRestrictionOf pairs u s i) (large : M.IsRestrictionOf pairs s g n)
    (inc : M.MemberSubset i n) : M.IsRestrictionOf pairs u g i := by
  refine ⟨small.1,?_⟩
  intro a x
  exact ⟨fun ax => ⟨((small.2 a x).mp ax).1,
      ((large.2 a x).mp ((small.2 a x).mp ax).2).2⟩,
    fun h => (small.2 a x).mpr ⟨h.1,(large.2 a x).mpr ⟨inc a h.1,h.2⟩⟩⟩

/-- In the final branch rank sequence, every relevant finite
ground path charge is exactly the checked value of its unique
minimum rank. This theorem is independent of any absoluteness
claim about the universal ground all-branch budget. -/
theorem packet_checked_finite_rank_match {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (arity : M.IsSetFunctionFromTo pairs K w w)
    {L} (table : PacketRankTable_d pairs w A U K D T t L)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g f : N.Domain} (map : PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f)
    {s a n h : M.Domain} (_hs : M.mem s T) (hn : M.mem n w)
    (fs : M.IsSetFunctionFromTo pairs s n D)
    (restg : N.IsRestrictionOf (pairing nz) (e s) g (e n))
    (ranks : PacketPathRanks_d pairs w A U K D T t s a n h) :
    ∀ i r, M.mem i n → ¬M.mem i a → Entry_d M i r h → Entry_d N (e i) (e r) f := by
  intro i r hi noi ir
  obtain_dep ⟨u,ut,rest,tu,rank⟩ := ranks.2 i hi noi r ir
  obtain_dep ⟨q,hq,uq⟩ := table.1.2.2 u ut
  have rankq : PacketRank_d pairs w A U K D T u q := by
    rcases table.2 u q uq with hit | bad
    · exact hit.2
    · exact (bad.1 tu).elim
  have eq := packet_rank_unique Z hw arity rankq rank
  subst q
  have inc := ((hw.isOrdinal kp).mem hn).transitive.memberSubset hi
  have restN := packet_image_ground_restriction Z nz e inj full fs rest inc
  have incN := (subset_iff e inj full).mpr inc
  have ug := packet_restriction_trans nz restN restg incN
  have hiw := (hw.isOrdinal kp).transitive n hn i hi
  have ei := (full w _).mpr ⟨i,hiw,rfl⟩
  have eu := (full T _).mpr ⟨u,ut,rfl⟩
  obtain_dep ⟨r',hr',ir'⟩ := map.1.2.2 (e i) ei
  have ur' := map.2 (e i) ei (e u) eu ug r' ir'
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have fe : N.IsSetFunctionFromTo (pairing nz) (e L) (e T) (e w) :=
    image_function_l e inj full table.1
  exact (fe.1.2 (e u) r' (e r) ur' ((edge u r L).mp uq)) ▸ ir'

end Formalizations.MeetingMADNegativeInner