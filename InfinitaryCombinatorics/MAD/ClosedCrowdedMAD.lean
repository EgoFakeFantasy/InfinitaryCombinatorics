import InfinitaryCombinatorics.MAD.CompletelyBaire
import InfinitaryCombinatorics.MAD.OrdinaryAvoidance
import InfinitaryCombinatorics.MAD.Analytic

/-!
# Countable closed subspaces without isolated points in MAD families

If open coordinate tests parametrize a MAD family, the parameter space
cannot be completely Baire. In the usual coding the closed set obtained
below is closed relative to the space of codes for the family.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MetrizableSpace X]
  {A : Set (Set ℕ)} {Z : Set ℕ}

theorem closed_crowded_of_not_completely_baire
    (h : ¬ ∀ F : Set X, IsClosed F → BaireSpace F) :
    ∃ W : Set X, IsClosed W ∧ W.Countable ∧ W.Nonempty ∧ Preperfect W := by
  by_contra none
  apply h
  apply ScatteredCountableClosed.iff_closed_baire.mp
  exact fun W hw hc hn hp => none ⟨W,hw,hc,hn,hp⟩

/-- It suffices that the traces on one positive set lie in the generated
ideal and meet every positive subset there in an infinite set. -/
theorem exists_closed_crowded_of_open_traces (ha : ADFamily A) (hz : ¬ InIdeal A Z)
    (D : X → Set ℕ) (op : ∀ n, IsOpen {p | n ∈ D p})
    (hs : ∀ p, InIdeal A (D p ∩ Z))
    (hit : ∀ Y ⊆ Z, ¬ InIdeal A Y → ∃ p, (Y ∩ D p).Infinite) :
    ∃ W : Set X, IsClosed W ∧ W.Countable ∧ W.Nonempty ∧ Preperfect W := by
  apply closed_crowded_of_not_completely_baire
  intro hb
  obtain ⟨Y,sub,pos,miss⟩ := avoid_open_family ha hb hz op hs
  obtain ⟨p,inf⟩ := hit Y sub pos
  exact inf (miss p)

/-- Any second countable metrizable parametrization of a MAD family by
open coordinate tests contains a countable closed set without isolated points. -/
theorem exists_closed_crowded_of_open_mad (h : MAD A) (D : X → Set ℕ)
    (op : ∀ n, IsOpen {p | n ∈ D p}) (eq : range D = A) :
    ∃ W : Set X, IsClosed W ∧ W.Countable ∧ W.Nonempty ∧ Preperfect W :=
  closed_crowded_of_not_completely_baire fun hb => not_mad_of_open_family hb op eq h

/-- The canonical Cantor codes of a MAD family have a nonempty countable
relatively closed subspace without isolated points. -/
theorem exists_closed_crowded_adCodes (h : MAD A) :
    ∃ W : Set (adCodes A), IsClosed W ∧ W.Countable ∧ W.Nonempty ∧ Preperfect W := by
  classical
  let D (x : adCodes A) := {n | x.val n = true}
  refine exists_closed_crowded_of_open_mad h D ?_ ?_
  · intro n
    have hc : Continuous (Subtype.val : adCodes A → (ℕ → Bool)) := continuous_subtypeVal
    exact (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : ℕ => Bool) n).comp hc)
  · apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · intro a ha
      let z (n : ℕ) := decide (n ∈ a)
      have eq : {n | z n = true} = a := by ext n; simp [z]
      have hz : z ∈ adCodes A := by
        change {n | z n = true} ∈ A
        rwa [eq]
      exact ⟨⟨z,hz⟩,eq⟩

end InfinitaryCombinatorics.MADTheory
