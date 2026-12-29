import InfinitaryCombinatorics.MAD.HistoryAnswers
import InfinitaryCombinatorics.MAD.FUFinPositive
import InfinitaryCombinatorics.MAD.ConvergenceChecks

/-!
# Joint positive convergence with adaptive compact targets

A permissible extension of the ideal may swallow some of the old
generators. Removing exactly those generators preserves the enlarged
ideal and makes the positive cluster theorem applicable. This supplies
the extension test for arbitrary mixtures of both compact target classes.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Invariants Cardinal
universe u

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)}

theorem ADMod.escapes_convergence {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T1Space X] (ha : ADMod J A) (hj : Admissible J)
    (valid : CountableUltraApprox X ∨ CountableFUFin X) (u : ℕ → X) :
    EscapesExtensions J A {s | ∃ x, s ∈ convergenceClass u x} := by
  intro K le hf proper
  have hk : Admissible K :=
    ⟨fun sm => proper (le_generatedMod K A _ sm),fun n => le _ (hj.2 n)⟩
  have active : ADMod K {a ∈ A | Positive K a} :=
    adMod_active_of_pairwise fun _ m _ n ne => le _ (ha.2 _ m _ n ne)
  have pos : Positive (generatedMod K {a ∈ A | Positive K a}) univ := by
    rw [generatedMod_active]
    exact proper
  obtain ⟨x,Z,_,hit,conv⟩ := active.fsigma_positive_limit hk hf valid pos u
  rw [generatedMod_active] at hit
  exact ⟨Z,⟨x,conv⟩,hit⟩

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {Q : Type u} {X : Q → Type}
    [∀ q, TopologicalSpace (X q)] [∀ q, T1Space (X q)] [∀ q, CompactSpace (X q)]

/-- The next space and sequence can depend on all earlier labels and
limits. A single positive set with finite intersections realizes them. -/
theorem OrthogonalSelection.adaptive_limits (sel : OrthogonalSelection J A I)
    (ha : ADMod J A) (hj : Admissible J)
    (valid : ∀ q, CountableUltraApprox (X q) ∨ CountableFUFin (X q))
    (u : ∀ q, ℕ → X q) (ask : ∀ i : I, (Iio i → (Σ q, X q)) → Q) :
    ∃ S : Set ℕ, Positive J S ∧ (∀ a ∈ A, (S ∩ a).Finite) ∧
      ∃ a : I → (Σ q, X q), ∀ i, (a i).1 = ask i (fun j => a j.val) ∧
        S ∈ convergenceClass (u (a i).1) (a i).2 :=
  sel.answers hj ask (fun q => convergenceClass (u q)) (fun q => ⟨u q 0⟩)
    (fun _ _ _ mem _ sub => convergenceClass_down mem sub)
    (fun q => ha.escapes_convergence hj (valid q) (u q))

/-- Below 𝔭 this holds on every positive domain for the generated ideal,
with no bound on the number of generators. -/
theorem ADMod.positive_adaptive_limits_of_lt_p (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) {Y : Set ℕ} (hy : Positive (generatedMod J A) Y)
    (size : #I < pseudoIntersectionNumber)
    (valid : ∀ q, CountableUltraApprox (X q) ∨ CountableFUFin (X q))
    (u : ∀ q, ℕ → X q) (ask : ∀ i : I, (Iio i → (Σ q, X q)) → Q) :
    ∃ S ⊆ Y, Positive (generatedMod J A) S ∧
      ∃ a : I → (Σ q, X q), ∀ i, (a i).1 = ask i (fun j => a j.val) ∧
        S ∈ convergenceClass (u (a i).1) (a i).2 :=
  ha.positive_answers_of_lt_p hj hf hy size ask (fun q => convergenceClass (u q))
    (fun q => ⟨u q 0⟩) (fun _ _ _ mem _ sub => convergenceClass_down mem sub)
    (fun q => ha.escapes_convergence hj (valid q) (u q))

end InfinitaryCombinatorics.MADTheory
