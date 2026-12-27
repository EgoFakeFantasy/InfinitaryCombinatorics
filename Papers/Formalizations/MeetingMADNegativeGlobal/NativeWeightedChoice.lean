import Formalizations.MeetingMADNegativeGlobal.NativeRichFallback
import Formalizations.MeetingMADNegativeGlobal.NativeRankBudgetSplit
import Formalizations.MeetingMADNegativeInner.NativeProper
import Formalizations.MeetingMADNegativeInner.NativePacketCapture
import Formalizations.MeetingMADNegativeInner.NativeFactorSize
import Formalizations.MeetingMADNegativeInner.FiniteRamsey
import Formalizations.MeetingMADNegativeInner.SelectiveSupplyNative

namespace Formalizations.MeetingMADNegativeGlobal.StageFactor
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner
open YesMetaZFC.SetTheory.Descriptive
open YesMetaZFC.SetTheory.Combinatorics FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ActualSelective_d / actualSelective_m (w E U) in M using I :=
  ⟪FilterZF.maximal_native_sat_l(w,U) ∧ (∀ Y ∈ U, ¬ finite_sat_l(w,Y)) ∧
    (∀ R, ∃ H ∈ U, homPair_sat_l(R,H)) ∧
    ∀ a ∈ E, ∃ B ∈ U, ∀ x, x ∈ B ↔ x ∈ w ∧ x ∉ a⟫

theorem actual_selective_iff {w E U : M.Domain} :
    ActualSelective_d pairs w E U ↔ NativeSelective pairs w E U := by
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.free.ultra,h.free.infinite,h.ramsey,h.avoids⟩⟩

/- Literal native weighted order selected only from the genuine
decoded MAD and actual source arities. All displayed parameters
are checked except the decoded graph, which has the actual value. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate WeightedRich_d / weightedRich_m (w K W h α r T A t) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ dyadicGrid_sat_l(w,K,W) ∧
    Narrow.budget_sat_l(w,h) ∧ dyadicBudget_sat_l(w,h) ∧
    ∃ E U D S, MADReflection.sectionRange_sat_l(w,α,r,E) ∧ madFamily_sat_l(w,E) ∧
      actualSelective_sat_l(w,E,U) ∧ packetAlphabet_sat_l(w,D) ∧
      fseq_space_sat_l(w,D,S) ∧ packetPoset_sat_l(w,E,U,K,D,S,A,T,t)⟫

noncomputable def weightedRich : BinarySchema 7 := {
  code := closedₛ weightedRich_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theorem weightedRich_read {w K W h α r T A t : M.Domain} :
    RichRelation_d weightedRich w K W h α r T A t ↔ WeightedRich_d pairs w K W h α r T A t := by
  simp only [RichRelation_d,weightedRich,schema_eval,weightedRich_sat_l pairs Z.1]
  rfl

/-- Top/orderedness extracted from the literal poset definition. -/
theorem packet_order_top {w E U K D S A T t : M.Domain}
    (pos : PacketPoset_d pairs w E U K D S A T t) :
    Cond_order_d M A T A ∧ Top_d (M:=M) A T t := by
  obtain_dep ⟨full,mem,rel,edge,ht⟩ := pos
  refine ⟨⟨fun p hp => (edge p p).mpr ⟨hp,hp,fun _ h => h⟩,?_,?_⟩,ht,?_⟩
  · intro p q r hp hq hr pq qr
    exact (edge p r).mpr ⟨hp,hr,fun x hx =>
      ((edge q r).mp qr).2.2 x (((edge p q).mp pq).2.2 x hx)⟩
  · intro p hp h
    exact (KP.mem_irrefl_d kp A ((edge p A).mp h).2.1).elim
  · intro p hp
    obtain_dep ⟨u,tree⟩ := ((mem p).mp hp).2
    exact (edge p t).mpr ⟨hp,ht,fun x hx => (full x).mpr
      ⟨tree.1.1 x hx,(tree.2.2.1 x hx).1⟩⟩

/-- At a genuine CH prefix with the reflected MAD, the actual rich
poset exists. Hence the preferred selector cannot use its fallback. -/
theorem weighted_rich_available {w K W h α r E κ P : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (bh : Narrow.Budget_d pairs w h) (dh : DyadicBudget_d pairs w h)
    (ranges : MADReflection.SectionRange_d M w α r E)
    (mad : MadFamily_d pairs w E) (one : M.IsHartogsNumber pairs κ w)
    (power : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs κ P) :
    ∃ T A t, RichRelation_d weightedRich w K W h α r T A t := by
  obtain_dep ⟨U,selective⟩ := selective_supply_CH_native Z hw mad one power ch
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have pos i k (ik : Entry_d M i k K) : M.mem o k := by
    obtain_dep ⟨P₀,pw,card⟩ := grid.2.1 i k ik
    obtain_dep ⟨f,bj⟩ := card.2
    obtain_dep ⟨a,ak,ao⟩ := bj.2 o ((pw o).mpr (fun x hx => (empty x hx).elim))
    have hk := grid.1.output_mem_of_pairMember ik
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 ho hk with eq | lt | gt
    · exact (empty a (eq.symm ▸ ak)).elim
    · exact lt
    · exact (empty k gt).elim
  obtain_dep ⟨D,S,A,T,t,alphabet,space,order,ord,top⟩ := packet_poset_exists Z hw grid.1 empty ho pos
    (selective.free.ultra.1.2.1) (A:=E)
  exact ⟨T,A,t,(weightedRich_read Z).mpr ⟨hw,grid,bh,dh,E,U,D,S,ranges,mad,
    (actual_selective_iff Z).mpr selective,alphabet,space,order⟩⟩

/-- The sole remaining local Laver table obligation, stated on the
literal already-constructed weighted poset and arbitrary native
finite decision tables. This is not an iteration hypothesis. -/
def WeightedTableCapture : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) w E U K D S A T t,
    N.IsOmega w → PacketAlphabet_d (pairing C) w D →
    Fseq_space_d (pairing C) w D S → NativeSelective (pairing C) w E U →
    N.IsSetFunctionFromTo (pairing C) K w w →
    PacketPoset_d (pairing C) w E U K D S A T t →
    ∀ a W, Narrow.Test_d (pairing C) w a W → Narrow.Captures N w a W A T

/-- All actual local semantic properties follow from the proper,
separative, size and table-capture theorems. -/
theorem weighted_rich_valid (cap : WeightedTableCapture.{u}) :
    RichValid.{u} weightedRich := by
  intro N C w K W h α r T A t rich
  obtain_dep ⟨hw,grid,bh,dh,E,U,D,S,ranges,mad,sel,alphabet,space,pos⟩ := (weightedRich_read C).mp rich
  have selective := (actual_selective_iff C).mp sel
  have raw := raw_hom_finite_of_selective C hw selective.free.ultra selective.free.infinite selective.ramsey
  obtain ⟨order,top⟩ := packet_order_top C pos
  refine ⟨⟨order.refl,order.trans⟩,top,⟨w,hw,native_packet_proper C hw alphabet space selective.free.infinite raw grid.1 pos⟩,
    native_packet_separative C hw space selective.free.infinite pos,?_,order,?_⟩
  · intro w' H k hw' power inf bound
    have eq := Structure.IsOmega.eq_l C.1 hw' hw
    subst w'
    exact native_packet_size_le C hw alphabet space pos power bound
  · intro w' G hw' gen
    have eq := Structure.IsOmega.eq_l C.1 hw' hw
    subst w'
    have z := ZFC.models_zf_l C
    let ez := preserves_zfc_l order C gen
    obtain_dep ⟨p,gp⟩ := gen.inhabited
    have gt := gen.upward p t gp top.1 (top.2 p (gen.proper p gp).1)
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l order z gen gt
    refine ⟨ez,e,chk,all,inj,?_⟩
    intro X family
    exact Narrow.captured_of_tables C hw order gen gt ez e chk all inj family
      (fun a W => cap N C w E U K D S A T t hw alphabet space selective grid.1 pos a W)

theorem weighted_selector_valid (cap : WeightedTableCapture.{u}) :
    Valid.{u} (preferred weightedRich) := preferred_valid weightedRich (weighted_rich_valid cap)

theorem weighted_table_capture : WeightedTableCapture.{u} := by
  intro N C w E U K D S A T t hw alphabet space selective arity pos a W test
  exact native_packet_capture C hw selective alphabet space arity pos test

/-- Exact native weighted/fallback local semantics, with every
one-step premise now discharged by actual proved native theorems. -/
theorem actual_weighted_selector_valid : Valid.{u} (preferred weightedRich) :=
  weighted_selector_valid weighted_table_capture

#print axioms weighted_table_capture
#print axioms actual_weighted_selector_valid
#print axioms actual_selective_iff
#print axioms weightedRich_read
#print axioms packet_order_top
#print axioms weighted_rich_available
#print axioms weighted_rich_valid
#print axioms weighted_selector_valid
end Formalizations.MeetingMADNegativeGlobal.StageFactor
