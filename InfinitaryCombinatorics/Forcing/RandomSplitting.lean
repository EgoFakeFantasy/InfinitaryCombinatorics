import InfinitaryCombinatorics.Forcing.RandomFubini

/-! Splitting all new infinite sets off countable support in the
measure algebra. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

noncomputable def digit (i : I) (b : Bool) (n : ℕ) : Algebra I :=
  value (prob I) ((fun x : Sample I => x i) ⁻¹' bit b n)

noncomputable def splitter (i : I) := digit i true

theorem digit_compl (i : I) (n : ℕ) : (splitter i n)ᶜ = digit i false n := by
  have mi : Measurable (fun x : Sample I => x i) := measurable_pi_apply _
  have e : (bit true n)ᶜ = bit false n := by ext x; simp [bit]
  unfold splitter digit
  rw [← e,preimage_compl,value_compl (mi (bit_meas _ _))]

theorem few_unsplit {v : ℕ → Algebra I} (hv : InfiniteName v) :
    {i | splits v (splitter i) ≠ ⊤}.Countable := by
  obtain ⟨f,mf,eq,S,c,off⟩ := read v
  apply c.mono
  intro i hi
  by_contra out
  have mi : Measurable (fun x : Sample I => x i) := measurable_pi_apply _
  have side (b : Bool) : infiniteValue (fun n => v n ⊓ digit i b n) = ⊤ := by
    refine infiniteValue_iff.mpr fun k => ?_
    let u (n : Set.Ici k) : Set (Sample I) :=
      (fun x => (f x,x i)) ⁻¹' ({z | z.1 n = true} ∩ Prod.snd ⁻¹' bit b n)
    have mu (n : Set.Ici k) : MeasurableSet (u n) := by
      have e : Measurable (fun x => f x n) := (measurable_pi_apply _).comp mf
      exact (e (measurableSet_singleton true)).inter (mi (bit_meas b n))
    have total : value (prob I) (⋃ n, u n) = ⊤ := by
      apply compl_eq_bot.mp
      rw [← value_compl (MeasurableSet.iUnion mu),value_bot (MeasurableSet.iUnion mu).compl]
      have null := miss_null mf (reading_infinite hv mf eq) (off i out) k b
      rw [preimage_compl,hit,preimage_iUnion] at null
      exact null
    rw [value_union mu] at total
    refine top_unique (total.ge.trans (iSup_le fun n =>
      le_iSup_of_le n.val (le_iSup_of_le n.property (le_inf ?_ ?_))))
    · exact (value_mono (show u n ⊆ {x | f x n = true} from fun _ h => h.1)).trans_eq (eq n)
    exact value_mono (fun _ h => h.2)
  apply hi
  unfold splits
  simp_rw [digit_compl]
  exact top_unique (le_inf (side true).ge (side false).ge)

end Random.Product

end InfinitaryCombinatorics.Forcing
