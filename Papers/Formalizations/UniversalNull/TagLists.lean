import Formalizations.UniversalNull.TagValues
import Formalizations.UniversalNull.CoverCoding

/-! All tag sequences bounded by a given ordinal fit in a single
list of length κ. Ranking the sequences by a bound on their entries
gives the two directions needed in the cardinal comparison. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

abbrev TagIndex := ℕ → SetOrder

theorem set_reads_all : ReadsEveryReal SetAlgebra TagIndex :=
  (tag_values_exhaust fairLaw (room_of_cof (small_wide fairLaw).large)).rename
    (codedCompletion fairLaw SetOrder)

def PairLists {J K : Type} (g : J → K → J) :=
  ∀ x y, ∃ k, g x k = y ∨ g y k = x

theorem tag_lists : ∃ g : TagIndex → CoverIndex → TagIndex, PairLists g := by
  classical
  have c := small_wide fairLaw
  have bound (t : TagIndex) : ∃ β : SetOrder, ∀ n, t n ≤ β := by
    obtain ⟨β,h⟩ := bound_small c.large
      (show #(range t) ≤ 𝔠 from (mk_le_aleph0_iff.mpr (countable_range t).to_subtype).trans
        aleph0_le_continuum)
    exact ⟨β,fun n => (h _ (mem_range_self n)).le⟩
  choose β h using bound
  have step (b : SetOrder) : ∃ f : CoverIndex → TagIndex, ∀ t : TagIndex,
      (∀ n, t n ≤ b) → ∃ k, f k = t := by
    have m : #(ℕ → Iic b) ≤ #CoverIndex := by
      rw [cover_size,mk_arrow,mk_nat,lift_id,lift_id]
      exact (power_le_power_right (c.bound b)).trans
        ((power_le_power_left (aleph0_pos.trans_le (aleph0_le_continuum.trans c.big)).ne'
          aleph0_le_continuum).trans c.power)
    obtain ⟨e⟩ := (show Nonempty ((ℕ → Iic b) ↪ CoverIndex) from m)
    let f := Function.extend e (fun t => fun n => (t n).val) (fun _ _ => b)
    refine ⟨f,fun t k => ?_⟩
    let u (n : ℕ) : Iic b := ⟨t n,k n⟩
    exact ⟨e u,e.injective.extend_apply _ _ _⟩
  choose f k using step
  refine ⟨fun t => f (β t),fun x y => ?_⟩
  rcases le_total (β x) (β y) with a|a
  · obtain ⟨i,b⟩ := k (β y) x fun n => (h x n).trans a
    exact ⟨i,.inr b⟩
  obtain ⟨i,b⟩ := k (β x) y fun n => (h y n).trans a
  exact ⟨i,.inl b⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
