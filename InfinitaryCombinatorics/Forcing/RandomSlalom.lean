import InfinitaryCombinatorics.Forcing.RandomAvoidance
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-! Every nonempty random product fails the Laver and Sacks properties
at each fixed width. Here the forbidden sets are ground sets. One
fixed coordinate works for every such sequence, even in a product
with a single row. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

open Localization

theorem escapes_ground (i : I) (h : ℕ → ℕ) :
    ∃ w : ℕ → ℕ → Algebra I, PartitionName w ∧
      ∀ s : Slalom (fun _ => ℕ) h,
        (⨆ k : ℕ, ⨅ n ≥ k, ⨅ a ∈ s.val n, (w n a)ᶜ) = ⊤ := by
  obtain ⟨r,budget⟩ := thin_rows h
  obtain ⟨w,hw,le⟩ := trial_name i r
  refine ⟨w,hw,fun s => ?_⟩
  let U (n : ℕ) := ⋃ a ∈ s.val n, success i (r n) a
  have m (n) : MeasurableSet (U n) :=
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => coord_le i _ (success_meas i _ a)
  have small : (∑' n, prob I (U n)) ≠ ∞ :=
    ((ENNReal.tsum_le_tsum fun n => trial_union i (r n) (h n) (s.val n) (s.property n)).trans_lt
      (budget.trans_le le_top)).ne
  have cover (n a) (ha : a ∈ s.val n) : w n a ≤ value (prob I) (U n) :=
    (le n a).trans (value_mono (subset_iUnion₂_of_subset a ha Subset.rfl))
  have all := tail_of_small_errors (D := fun _ => Unit)
    (v := fun _ _ => ⊤) (w := w) m small (F := fun n _ => s.val n)
    (fun n _ a ha => inf_le_right.trans (cover n a ha))
  simpa only [tailValue,iInf_unique,top_inf_eq,not_not] using all

theorem not_sacksAt (I : Type) [Nonempty I] (h : ℕ → ℕ) :
    ¬ SacksAt (Algebra I) h := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨w,hw,avoid⟩ := escapes_ground i h
  intro sacks
  obtain ⟨q,_,pos,s,cap⟩ := sacks w hw ⊤ top_ne_bot
  obtain ⟨k,nz⟩ := compatible_piece pos (le_top.trans (avoid s).ge)
  obtain ⟨a,ha⟩ := hw.possible nz k
  have mem := event_of_compatible (T := (· ∈ s.val k)) hw ha
    (inf_le_left.trans (cap k))
  have l : (⨅ n ≥ k, ⨅ b ∈ s.val n, (w n b)ᶜ) ≤ (w k a)ᶜ :=
    (iInf_le _ k).trans ((iInf_le _ (show k ≥ k from le_rfl)).trans
      ((iInf_le _ a).trans (iInf_le _ mem)))
  exact ha (bot_unique ((inf_le_inf_right _ (inf_le_right.trans l)).trans compl_inf_eq_bot.le))

theorem not_laverAt (I : Type) [Nonempty I] (h : ℕ → ℕ) :
    ¬ LaverAt (Algebra I) h :=
  fun l => not_sacksAt I h (sacksAt_iff.mpr ⟨bounding (prob I),l⟩)

theorem not_laver (I : Type) [Nonempty I] : ¬ LaverProperty (Algebra I) :=
  fun h => not_laverAt I Nat.succ (h _ Nat.succ_pos
    (Filter.tendsto_atTop_mono (fun n => Nat.le_succ n) Filter.tendsto_id))

end Random.Product

end InfinitaryCombinatorics.Forcing
