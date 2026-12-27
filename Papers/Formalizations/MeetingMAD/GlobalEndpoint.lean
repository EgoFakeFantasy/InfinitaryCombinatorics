import Formalizations.MeetingMAD.GlobalDetectorAdapter
import Formalizations.MeetingMAD.GlobalLimitFrame

namespace Formalizations.MeetingMAD
open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate
open SetIdeal PcfProject.Ideal

/-- Only successor-cardinal frames are a remaining weak-square issue.
The initial slice and all limit-cardinal frames have already been built. -/
def SuccessorFrameSupply : Prop :=
  ∀ (R : RoleChannels) {Y : Set GIndex} {κ : Cardinal} (d : ℕ),
    boundingNumber ≤ κ → TimeConvex Y →
    InitialOrder Y (Order.succ κ) →
      Nonempty (ReaderLocalFrame R Y (Order.succ κ) d)

theorem local_frames_of_regular_and_successor
    (regular : ReaderSupplyOnRegular) (successors : SuccessorFrameSupply)
    (R : RoleChannels) {Y : Set GIndex} {κ : Cardinal} (d : ℕ)
    (bκ : boundingNumber < κ) (conv : TimeConvex Y) (ord : InitialOrder Y κ) :
    Nonempty (ReaderLocalFrame R Y κ d) := by
  by_cases h : ∃ ρ : Cardinal, Order.succ ρ = κ
  · obtain ⟨ρ,rfl⟩ := h
    exact successors R d (Order.lt_succ_iff.mp bκ) conv ord
  · have lim (ρ : Cardinal) (lt : ρ < κ) : Order.succ ρ < κ :=
      lt_of_le_of_ne (Order.succ_le_of_lt lt) (fun e => h ⟨ρ,e⟩)
    exact reader_limit_frame R d conv ord bκ lim regular

/-- All combinatorial and source-local work is now composed into one
complete square-MAD theorem from the precise ordinal inputs. -/
theorem square_mad_from_ordinal_inputs
    {T : Type} (hT : #T ≤ #GIndex) (u : T → ℕ → GIndex)
    (cover : ∀ Y : Set GIndex, Y.Countable → ∃ t, Y ⊆ range (u t))
    (regular : ReaderSupplyOnRegular) (successors : SuccessorFrameSupply) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ Katetov (generatedIdeal A) squareIdeal := by
  rcases le_or_gt R0.splittingNumber boundingNumber with h | h
  · exact square_mad_small_height_from_readers h hT u cover
  · obtain ⟨C⟩ := reader_calendar_of_frames h hT u cover
      (local_frames_of_regular_and_successor regular successors)
    exact square_mad_from_calendar C

end Formalizations.MeetingMAD