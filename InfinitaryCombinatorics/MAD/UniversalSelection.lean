import InfinitaryCombinatorics.MAD.ObstructionTransfer
import InfinitaryCombinatorics.MAD.OrdinarySelection

/-!
# Universal positive selection from unweighted width tests

A test on the target uses only disjoint finite blocks. It does not
record how many points of the source map to a given target value.
Below both the almost disjointness and splitting numbers these tests
alone suffice for all finite-to-one maps, including the ordinary case.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

variable {ι : Type} {K : ι → SetIdeal ℕ} {θ : Cardinal.{0}}

/-- All tests are on the target. The blocks need not cover the domain. -/
def NoWidthObstruction (K : ι → SetIdeal ℕ) (θ : Cardinal.{0}) : Prop :=
  ∀ C : ℕ → Set ℕ, (∀ n, (C n).Finite) →
    Pairwise (fun i j => Disjoint (C i) (C j)) →
    ∀ T : Set ℕ, ¬ TraceObstruction K (blockWidth C) T θ

/-- Quantify over both types of base ideal, all domains, old families
of size at most θ, and all finite-to-one maps. -/
def UniversalSelection (K : ι → SetIdeal ℕ) (θ : Cardinal.{0}) : Prop :=
  ∀ (p : ℕ → ℕ), FiniteToOne p → ∀ T : Set ℕ,
    PositiveSelection (fun i => (K i).restrictAlong p) (PcfProject.Ideal.finiteSet ℕ) T θ ∧
    ∀ C : ℕ → Set ℕ, (∀ n, (C n).Finite) →
      Pairwise (fun i j => Disjoint (C i) (C j)) →
      PositiveSelection (fun i => (K i).restrictAlong p) (blockWidth C) T θ

theorem NoWidthObstruction.universal (none : NoWidthObstruction K θ)
    (orth : OrthogonalIdeals K) (hk : ∀ i, PIdeal (K i))
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber) :
    UniversalSelection K θ := by
  have dense := fun (D : Set ℕ) (h : D.Infinite) => component_density none h
  intro p hp T
  refine ⟨ordinary_selection_of_density hp size dense,fun C hc dis => ?_⟩
  by_cases proper : (blockWidth C).IsProper
  · apply (positiveSelection_iff (blockWidth_admissible proper)
      (orth.restrictAlong hp) (fun i => (hk i).restrictAlong hp)).mpr
    intro obs
    obtain ⟨W,_,inj,test⟩ := obs.injective_refinement orth hp size split hc dis dense
    exact none _ (imageBlocks_finite p W hc) (imageBlocks_disjoint inj dis) _ test
  intro A _ _ _ _ pos
  exact (pos (le_generatedMod _ _ _ ((blockWidth C).subset_small
    (not_not.mp proper) fun _ _ => trivial))).elim

/-- Necessity uses just the identity map. -/
theorem UniversalSelection.noWidthObstruction (h : UniversalSelection K θ)
    (orth : OrthogonalIdeals K) : NoWidthObstruction K θ := by
  intro C hc dis T obs
  have proper : (blockWidth C).IsProper := fun all =>
    obs.1 (le_generatedMod _ _ _ ((blockWidth C).subset_small all fun _ _ => trivial))
  have id_eq : (fun i => (K i).restrictAlong (id : ℕ → ℕ)) = K := by
    funext i
    apply PcfProject.Ideal.ext
    intro q
    have hq := small_restrictAlong_iff (K i) id {x | q x}
    rw [image_id] at hq
    exact hq
  have sel := (h id (fun _ fin => fin) T).2 C hc dis
  rw [id_eq] at sel
  exact obs.not_selection (blockWidth_admissible proper) orth sel

theorem universalSelection_iff (orth : OrthogonalIdeals K) (hk : ∀ i, PIdeal (K i))
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber) :
    UniversalSelection K θ ↔ NoWidthObstruction K θ :=
  ⟨fun h => h.noWidthObstruction orth,fun h => h.universal orth hk size split⟩

/-- In the chain case both the trace tests and the obstruction itself
can be stated on the target, independently of the finite-to-one map. -/
theorem universalSelection_chains_iff {A : ι → ℕ → Set ℕ}
    (dec : ∀ i, Antitone (A i))
    (orth : OrthogonalIdeals (fun i => chainPIdeal (A i)))
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber) :
    let L := fun i => chainPIdeal (A i)
    UniversalSelection L θ ↔
      ∀ C : ℕ → Set ℕ, (∀ n, (C n).Finite) →
        Pairwise (fun i j => Disjoint (C i) (C j)) →
        ∀ T : Set ℕ, Positive (generatedMod (blockWidth C) (componentSets L)) T →
          #(activeTraces L (blockWidth C) T) ≤ θ →
          ∃ i ∈ activeTraces L (blockWidth C) T, ¬ WidthLoss (A i) C T := by
  intro L
  rw [universalSelection_iff orth (fun i => chainPIdeal_pIdeal _) size split]
  constructor
  · intro no C hc dis T pos le
    by_contra! h
    exact no C hc dis T ⟨pos,le,fun i hi =>
      (hasTraceMaximum_blockWidth_iff (dec i) hc (locallyFinite_of_disjoint dis)).mpr (h i hi)⟩
  rintro h C hc dis T ⟨pos,le,top⟩
  obtain ⟨i,hi,fail⟩ := h C hc dis T pos le
  exact fail ((hasTraceMaximum_blockWidth_iff (dec i) hc
    (locallyFinite_of_disjoint dis)).mp (top i hi))

end InfinitaryCombinatorics.MADTheory
