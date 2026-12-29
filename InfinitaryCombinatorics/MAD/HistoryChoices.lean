import InfinitaryCombinatorics.MAD.PositiveHistory
import InfinitaryCombinatorics.MAD.CalibreLocalization

/-!
# Choosing sets outside every compatible Fσ extension

The extension test allows a generator to become small in the new
ideal. Localization tests the choices against any positive restriction.
The orthogonal selection principle records a single common positive
set having finite intersection with every generator.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {I : Type} [LinearOrder I] {J : SetIdeal ℕ} {A : Set (Set ℕ)}

/-- Every Fσ extension compatible with the generators admits an answer. -/
def EscapesExtensions (J : SetIdeal ℕ) (A D : Set (Set ℕ)) : Prop :=
  ∀ K : SetIdeal ℕ, PcfProject.Ideal.Le J K → FSigma K → (generatedMod K A).IsProper →
    ∃ d ∈ D, Positive (generatedMod K A) d

theorem EscapesExtensions.dense {D : Set (Set ℕ)} (esc : EscapesExtensions J A D)
    (hf : FSigma J) {B : Set ℕ} (pos : Positive (generatedMod J A) B) :
    ∃ d ∈ D, Positive (generatedMod J A) (d ∩ B) := by
  have le : PcfProject.Ideal.Le J (J.localize (· ∈ B)) :=
    fun _ sm => J.subset_small sm fun _ h => h.1
  have proper : (generatedMod (J.localize (· ∈ B)) A).IsProper := by
    rw [← generatedMod_localize]
    exact fun sm => pos ((generatedMod J A).subset_small sm fun _ h => ⟨trivial,h⟩)
  obtain ⟨d,mem,hit⟩ := esc _ le (hf.localize B) proper
  rw [← generatedMod_localize] at hit
  exact ⟨d,mem,hit⟩

theorem EscapesExtensions.infinite_part {D : Set (Set ℕ)} (esc : EscapesExtensions J A D)
    (hj : Admissible J) : EscapesExtensions J A {d ∈ D | d.Infinite} := by
  intro K le hf proper
  obtain ⟨d,mem,hit⟩ := esc K le hf proper
  exact ⟨d,⟨mem,fun fin => hit (le_generatedMod K A _ (le _ (hj.finite_small fin)))⟩,hit⟩

/-- The joint requirement on an adaptive sequence of questions. Each
question is a family of infinite sets indexed by the full set history. -/
def OrthogonalSelection (J : SetIdeal ℕ) (A : Set (Set ℕ)) (I : Type) [LinearOrder I] : Prop :=
  ∀ D : SetQuestions I, (∀ i h, ∀ d ∈ D i h, d.Infinite) →
    (∀ i h, EscapesExtensions J A (D i h)) →
    ∃ f : I → Set ℕ, (∀ i, f i ∈ D i (fun j => f j.val)) ∧
      ∃ X : Set ℕ, Positive J X ∧ (∀ a ∈ A, (X ∩ a).Finite) ∧
        ∀ i, AlmostSubset X (f i)

/-- Finite options can be discarded at every node of the tree. -/
theorem OrthogonalSelection.run (sel : OrthogonalSelection J A I) (hj : Admissible J)
    (D : SetQuestions I) (ok : ∀ i h, EscapesExtensions J A (D i h)) :
    ∃ f : I → Set ℕ, (∀ i, f i ∈ D i (fun j => f j.val)) ∧
      ∃ X : Set ℕ, Positive J X ∧ (∀ a ∈ A, (X ∩ a).Finite) ∧
        ∀ i, AlmostSubset X (f i) := by
  obtain ⟨f,mem,rest⟩ := sel (fun i h => {d ∈ D i h | d.Infinite})
    (fun _ _ _ h => h.2) (fun i h => (ok i h).infinite_part hj)
  exact ⟨f,fun i => (mem i).1,rest⟩

/-- Below 𝔭 the extension test yields a common positive pseudointersection
inside any prescribed positive domain, even for a large family A. -/
theorem ADMod.select_extensions_of_lt_p [WellFoundedLT I] (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) {Y : Set ℕ} (hy : Positive (generatedMod J A) Y)
    (size : #I < pseudoIntersectionNumber) (D : SetQuestions I)
    (ok : ∀ i h, EscapesExtensions J A (D i h)) :
    ∃ f : I → Set ℕ, (∀ i, f i ∈ D i (fun j => f j.val)) ∧
      ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ ∀ i, AlmostSubset Z (f i) :=
  ha.select_dense_of_lt_p hj hf hy size D (fun i h _ _ pos => (ok i h).dense hf pos)

/-- The size bound on A is used only for the final refinement to
finite intersections. -/
theorem ADMod.orthogonalSelection_of_lt_p [WellFoundedLT I] (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (proper : (generatedMod J A).IsProper)
    (size : #I < pseudoIntersectionNumber) (few : #A < pseudoIntersectionNumber) :
    OrthogonalSelection J A I := by
  intro D _ ok
  obtain ⟨f,mem,Z,_,pos,below⟩ :=
    ha.select_extensions_of_lt_p hj hf (Y := univ) proper size D ok
  obtain ⟨X,sub,hx,thin⟩ := refine_fin_inter_of_lt_p hf few pos
  exact ⟨f,mem,X,hx,thin,fun i => (almostSubset_of_subset sub).trans (below i)⟩

end InfinitaryCombinatorics.MADTheory
