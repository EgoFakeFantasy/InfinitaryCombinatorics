import InfinitaryCombinatorics.Forcing.RandomCollision
import InfinitaryCombinatorics.Forcing.TailValue

/-! Avoidance of named finite forbidden sets with a width fixed in
the ground universe. The choice of row works off a countable support
of each name, without a uniform bound on the widths. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

open Filter

theorem tail_of_small_errors {D : ℕ → Type} {v : ∀ n, D n → Algebra I}
    {w : ℕ → ℕ → Algebra I} {U : ℕ → Set (Sample I)} (meas : ∀ n, MeasurableSet (U n))
    (small : (∑' n, prob I (U n)) ≠ ∞) {F : ∀ n, D n → Finset ℕ}
    (inc : ∀ n a b, b ∈ F n a → v n a ⊓ w n b ≤ value (prob I) (U n)) :
    tailValue (fun n a b => b ∉ F n a) v w = ⊤ := by
  let G (k : ℕ) := ⋂ n ≥ k, (U n)ᶜ
  have m (k) : MeasurableSet (G k) :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (meas n).compl
  have full : value (prob I) (⋃ k, G k) = ⊤ := by
    rw [← compl_eq_bot,← value_compl (MeasurableSet.iUnion m),
      value_bot (MeasurableSet.iUnion m).compl]
    refine measure_mono_null ?_
      (measure_setOf_frequently_eq_zero (μ := prob I) (p := fun n x => x ∈ U n) small)
    intro x hx avoid
    obtain ⟨k,hk⟩ := eventually_atTop.1 avoid
    exact hx (mem_iUnion.mpr ⟨k,mem_iInter₂.mpr hk⟩)
  rw [value_union m] at full
  refine top_unique (full.ge.trans (iSup_mono fun k => le_iInf fun n => le_iInf fun hn =>
    le_iInf fun a => le_iInf fun b => le_iInf fun bad => ?_))
  exact (value_mono (show G k ⊆ (U n)ᶜ from iInter₂_subset n hn)).trans
    ((value_compl (meas n)).le.trans (compl_le_compl (inc n a b (not_not.mp bad))))

theorem avoidance {D : ℕ → Type} [∀ n, Countable (D n)] {h : ℕ → ℕ}
    (F : ∀ n, D n → Finset ℕ) (width : ∀ n a, (F n a).card ≤ h n) :
    ∃ w : I → ℕ → ℕ → Algebra I, (∀ i, PartitionName (w i)) ∧
      ∀ v, PartitionName v →
        {i | tailValue (fun n a b => b ∉ F n a) v (w i) ≠ ⊤}.Countable := by
  obtain ⟨r,budget⟩ := thin_rows h
  choose w hw hit using fun i : I => trial_name i r
  refine ⟨w,hw,fun v hv => ?_⟩
  choose S c hs using fun n => collision (v n) (hv.2 n) (F n) (width n) (r n)
  refine (countable_iUnion c).mono fun i hi => ?_
  by_contra out
  choose U m bound inc using fun n => hs n i (fun e => out (mem_iUnion.mpr ⟨n,e⟩))
  exact hi (tail_of_small_errors m
    ((ENNReal.tsum_le_tsum bound).trans_lt (budget.trans_le le_top)).ne
    (fun n a b hb => (inf_le_inf_left _ (hit i n b)).trans (inc n a b hb)))

end Random.Product

end InfinitaryCombinatorics.Forcing
