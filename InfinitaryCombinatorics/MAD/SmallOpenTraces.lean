import InfinitaryCombinatorics.MAD.ModuloPPlus
import Mathlib.Topology.Bases

/-!
# Avoiding exceptional traces on open sets

It suffices to avoid the exceptional generators for a countable basis.
Every bad positive subset of the refinement would have a positive trace
on one of these generators, which meets the refinement only finitely.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set SetIdeal TopologicalSpace

/-- Shrink Z while keeping it positive for the generated ideal, so that
the exclusion of bad sets extends to all subsets positive for J. -/
theorem ADMod.shrink_bad {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Z : Set ℕ}
    (ha : ADMod J A) (hj : Admissible J) (hp : PositivePseudointersections J)
    (hz : Positive (generatedMod J A) Z) (bad : Set X → Set ℕ → Prop)
    (hd : ∀ {U : Set X} {S T : Set ℕ}, S ⊆ T → bad U T → bad U S)
    (hm : ∀ {U V : Set X} {S : Set ℕ}, V ⊆ U → bad U S → bad V S)
    (good : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∀ W ⊆ Z, Positive (generatedMod J A) W → ¬ bad U W)
    (few : ∀ U : Set X, IsOpen U → U.Nonempty →
      {a ∈ A | ∃ W ⊆ Z ∩ a, Positive J W ∧ bad U W}.Countable) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ W ⊆ Y, Positive J W → ¬ bad U W := by
  let F (U : Set X) := {a ∈ A | ∃ W ⊆ Z ∩ a, Positive J W ∧ bad U W}
  let B := ⋃ U ∈ countableBasis X, F U
  have hc : B.Countable := (countable_countableBasis X).biUnion fun U hU =>
    few U (isOpen_of_mem_countableBasis hU) (nonempty_of_mem_countableBasis hU)
  have sub : B ⊆ A := by
    intro a h
    obtain ⟨U,_,haU⟩ := mem_iUnion₂.mp h
    exact haU.1
  obtain ⟨Y,hY,pos,thin⟩ := refine_generated_positive_of_countable ha hj hp hz hc sub
  refine ⟨Y,hY,pos,?_⟩
  intro U ho ne W hW pw hb
  have hWZ := hW.trans hY
  have small : (generatedMod J A).Small (· ∈ W) := by
    by_contra h
    exact good U ho ne W hWZ h hb
  obtain ⟨x,hx⟩ := ne
  obtain ⟨V,hV,_,hVU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx ho
  apply pw
  apply J.subset_small (ha.supportMod_covers (s := W) small)
  intro n hn
  refine ⟨hn,?_⟩
  rintro ⟨a,hit,_⟩
  have mem : a ∈ B := mem_iUnion₂.mpr ⟨V,hV,hit.1,W ∩ a,
    inter_subset_inter_left a hWZ,hit.2,hd inter_subset_left (hm hVU hb)⟩
  exact hit.2 (hj.finite_small ((thin a mem).subset (inter_subset_inter_left a hW)))

end InfinitaryCombinatorics.MADTheory
