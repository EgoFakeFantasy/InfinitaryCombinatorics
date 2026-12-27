import Formalizations.MeetingMADInner.SuccessorFrames
import Formalizations.MeetingMAD.GlobalLimitFrame

/-! # The actual all-height reader calendar from no inner measurable -/
namespace Formalizations.MeetingMADInner
open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate
open SetIdeal PcfProject.Ideal DoddJensen
open Formalizations.MeetingMAD

theorem readerSupplyOnRegular_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0}) :
    ReaderSupplyOnRegular := by
  intro Y κ hY hk hr
  obtain ⟨T,hT,v,hv⟩ := reader_sequences_on_set no Y hY hk (by rw [hr.cof_ord]; exact hk)
  let u (t : T) (n : ℕ) := (v t n).val
  refine ⟨⟨T,u,fun t => range_subset_iff.mpr (fun n => (v t n).property),hT,?_⟩⟩
  intro Z hZ hsub
  obtain ⟨t,ht⟩ := hv (Subtype.val ⁻¹' Z) (hZ.preimage Subtype.val_injective)
  refine ⟨t,fun z hz => ?_⟩
  obtain ⟨n,hn⟩ := ht (show (⟨z,hsub hz⟩ : Y) ∈ Subtype.val ⁻¹' Z from hz)
  exact ⟨n,congrArg Subtype.val hn⟩

/-- Every level, successor or limit, is now supplied without a local
frame hypothesis. -/
theorem localFrame_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0})
    (R : RoleChannels) {Y : Set SIndex} {ρ : Cardinal.{0}} (d : ℕ)
    (hb : boundingNumber < ρ) (hY : TimeConvex Y) (ord : InitialOrder Y ρ) :
    Nonempty (ReaderLocalFrame R Y ρ d) := by
  by_cases h : ∃ κ : Cardinal.{0}, Order.succ κ = ρ
  · obtain ⟨κ,rfl⟩ := h
    exact successorFrame_of_noInnerMeasurable no R Y d hY ord (Order.lt_succ_iff.mp hb)
  · have lim (κ : Cardinal.{0}) (lt : κ < ρ) : Order.succ κ < ρ :=
      lt_of_le_of_ne (Order.succ_le_of_lt lt) (fun e => h ⟨κ,e⟩)
    exact reader_limit_frame R d hY ord hb lim (readerSupplyOnRegular_of_noInnerMeasurable no)

/-- Actual full high reader calendar, no abstract read or local-table
hypothesis. The countably directed prefix bookkeeping is the compiled
calendar recursion, using this module's literal local frames. -/
theorem readerCalendar_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0})
    (bs : boundingNumber < R0.splittingNumber) : Nonempty ReaderCalendar := by
  obtain ⟨T,hT,u,hu⟩ := reader_sequences_of_noInnerMeasurable no
  exact reader_calendar_of_frames bs hT u hu
    (fun R _ _ d hb conv ord => localFrame_of_noInnerMeasurable no R d hb conv ord)

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.readerSupplyOnRegular_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.localFrame_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.readerCalendar_of_noInnerMeasurable