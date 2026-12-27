import Formalizations.MeetingMADNegative.NativeKatetov

/-!
# Summable-source reduction transfers to every tall proper Exh source

This uses the library's actual lsc submeasure, exhaustion ideal and
summable ideal. It is the concrete analytic-P-ideal transfer once a
Solecki exhaustion representation is supplied.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal
open scoped ENNReal NNReal BigOperators

theorem fixed_native_summable_rows (v : ℕ → ℝ≥0)
    (h sizeMin : ℕ → ℕ) (ht : Tall (summableIdeal v)) :
    Nonempty (FixedWeightRows (fun n => (v n : ℝ≥0∞)) h sizeMin) :=
  fixed_weight_rows _ h sizeMin (fun _ => ENNReal.coe_lt_top) ((summable_tall_iff v).mp ht)

/-- Singleton weights of a tall proper exhaustion ideal give a literal
summable subideal, with no change of domain and no new weight source. -/
theorem summable_below_tall_exh {φ : Set ℕ → ℝ≥0∞}
    (s : IsSubmeasure φ) (lsc : LowerSC φ)
    (tall : Tall s.exh) (proper : s.exh.IsProper) :
    ∃ v : ℕ → ℝ≥0, Tall (summableIdeal v) ∧ (summableIdeal v).IsProper ∧
      Katetov (summableIdeal v) s.exh := by
  classical
  let v (i : ℕ) := (φ {i}).toNNReal
  have hv (i : ℕ) : (v i : ℝ≥0∞) = φ {i} := ENNReal.coe_toNNReal (s.singleton i)
  have hsmall : ∀ X : Set ℕ, (summableIdeal v).Small (· ∈ X) → s.exh.Small (· ∈ X) := by
    intro X hX
    let a (i : ℕ) : Set ℕ := if i ∈ X then {i} else ∅
    have ha (i : ℕ) : (a i).Finite := by
      by_cases h : i∈X <;> simp [a,h]
    have hsum : (∑' i, φ (a i)) ≠ ∞ := by
      have hEq : ∀ i, φ (a i) = X.indicator (fun n => (v n : ℝ≥0∞)) i := by
        intro i
        by_cases hi : i ∈ X
        · simp [a,hi,hv]
        · simp [a,hi,s.empty]
      simpa only [hEq] using (summable_small v X).mp hX
    have hu := s.sum_exh lsc a (fun i => s.finite_exh (ha i)) hsum
    apply s.exh.subset_small hu
    intro i hi
    exact Set.mem_iUnion.mpr ⟨i,by simp [a,hi]⟩
  refine ⟨v,?_,?_,⟨id,?_⟩⟩
  · apply (summable_tall_iff v).mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (s.tall_exh_iff lsc).mp tall ε hε
    exact ⟨n,fun i hi => (hv i).trans_le (hn i hi)⟩
  · intro hp
    exact proper (hsmall Set.univ hp)
  · intro X hX
    simpa using hsmall X hX

/-- The fixed-summable nonexistence receiver transfers to every actual
tall proper exhaustion representation. -/
theorem all_summable_reductions_to_exh (A : Set (Set ℕ))
    (all : ∀ v : ℕ → ℝ≥0, Tall (summableIdeal v) →
      (summableIdeal v).IsProper → Katetov (generatedIdeal A) (summableIdeal v))
    {φ : Set ℕ → ℝ≥0∞} (s : IsSubmeasure φ) (lsc : LowerSC φ)
    (tall : Tall s.exh) (proper : s.exh.IsProper) :
    Katetov (generatedIdeal A) s.exh := by
  obtain ⟨v,hv,hp,hsub⟩ := summable_below_tall_exh s lsc tall proper
  exact (all v hv hp).trans hsub

#print axioms summable_below_tall_exh
#print axioms all_summable_reductions_to_exh

end Formalizations.MeetingMADNegative
