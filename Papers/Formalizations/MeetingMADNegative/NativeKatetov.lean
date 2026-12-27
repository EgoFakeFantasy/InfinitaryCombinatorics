import Formalizations.MeetingMADNegative.MenuReceipt
import Formalizations.MeetingMADNegative.FixedWeightRows
import Formalizations.MeetingMADNegative.SelectiveSpacing
import InfinitaryCombinatorics.MAD.Ideal
import InfinitaryCombinatorics.Filters.Reductions
import InfinitaryCombinatorics.Filters.Summable

/-!
# Bridge to the library's actual generated ideal and Katětov relation

All source coordinates are reassembled by the literal equivalence with
the entire natural numbers. The endpoint is the library's own
summableIdeal, not a new proxy ideal.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal
open scoped ENNReal NNReal BigOperators

theorem native_mad_unbounded_hit {E : Set (Set ℕ)} (h : MAD E) :
    ∀ H : Set ℕ, UnboundedCarrier H → ∃ a ∈ E, UnboundedCarrier (a∩H) := by
  intro H hH
  obtain ⟨a,ha,hinf⟩ := h.2 H (Set.infinite_iff_exists_gt.mpr hH)
  exact ⟨a,ha,Set.infinite_iff_exists_gt.mp (by simpa [Set.inter_comm] using hinf)⟩

/-- A literal row injection pays singleton preimages from the summable
row maxima. Repetition across distinct packet rows is harmless. -/
theorem singleton_preimage_of_row_injective {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (m : ℕ → ℝ≥0∞) (hm : ∀ n, m n < ∞)
    (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hsum : (∑' n, m n) < ∞)
    (inj : ∀ n, Function.Injective (fun i : Fin (k n) => f ⟨n,i⟩)) :
    ∀ x : ℕ, preimageCost v f {x} < ∞ := by
  classical
  intro x
  have hh : ∀ n, (hitIndices f {x} n).card ≤ 1 := by
    intro n
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have he : f ⟨n,i⟩ = x := (mem_hitIndices f {x} n i).mp hi
    have he' : f ⟨n,j⟩ = x := (mem_hitIndices f {x} n j).mp hj
    exact inj n (he.trans he'.symm)
  exact finite_preimageCost_of_eventual_hits v f {x} m (fun _ => 1) hm hv
    (by simpa using hsum) 0 (fun n _ => hh n)

/-- The actual Katětov reduction to the original fixed summable ideal,
given the permanent actor receipts and bijective source interval map. -/
theorem native_katetov_of_weight_receipts (v : ℕ → ℝ≥0)
    (h sizeMin : ℕ → ℕ) (R : FixedWeightRows (fun n => (v n : ℝ≥0∞)) h sizeMin)
    (E A : Set (Set ℕ)) (f : (Σ n, Fin (R.k n)) → ℕ)
    (hEA : E ⊆ A) (hAD : ADFamily A)
    (inj : ∀ n, Function.Injective (fun i : Fin (R.k n) => f ⟨n,i⟩))
    (old : ∀ a ∈ E, ∃ r : ℕ → ℕ,
      (∑' n, (r n : ℝ≥0∞)*R.m n) < ∞ ∧
      ∃ N : ℕ, ∀ n ≥ N, (hitIndices f a n).card ≤ r n)
    (new : ∀ a ∈ A, a ∉ E →
      ∃ M : ∀ n, Finset (Finset (Fin (R.k n))),
        MenuPoisonReceipt E f h R.m M ∧
        ∃ N : ℕ, ∀ n ≥ N, hitIndices f a n ∈ M n) :
    Katetov (generatedIdeal A) (summableIdeal v) := by
  classical
  let v' : (Σ n, Fin (R.k n)) → ℝ≥0∞ := fun x => v (R.encode x)
  have hactors : ∀ a ∈ A, preimageCost v' f a < ∞ :=
    final_actors_menu_receipts E A v' f h R.m R.m_finite R.weight_le
      R.width_sum hEA hAD.2 old new
  have hsingle : ∀ x : ℕ, preimageCost v' f {x} < ∞ :=
    singleton_preimage_of_row_injective v' f R.m R.m_finite R.weight_le R.max_sum inj
  let g : ℕ → ℕ := f ∘ R.encode.symm
  refine ⟨g,?_⟩
  intro X hX
  change InIdeal A X at hX
  obtain ⟨F,hF,hFA,hcov⟩ := hX
  have he : (⋃₀ F : Set ℕ) = ⋃ a ∈ F, a := by
    ext x
    simp
  have hfin : (X \ ⋃₀ F).Finite := by
    rw [he]
    exact hcov
  have hp := generated_ideal_preimageCost v' f A hactors hsingle X F hF hFA hfin
  apply (summable_small v _).mpr
  apply ne_of_lt
  rw [← R.encode.tsum_eq]
  simpa [g,v',preimageCost,Set.indicator_apply,Function.comp_def] using hp

#print axioms native_mad_unbounded_hit
#print axioms native_katetov_of_weight_receipts

end Formalizations.MeetingMADNegative

