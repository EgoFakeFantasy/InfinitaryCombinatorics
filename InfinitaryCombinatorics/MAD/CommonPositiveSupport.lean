import InfinitaryCombinatorics.MAD.CommonPositiveMaximal

/-!
# Simultaneous solutions read off from the support spectrum

Infinite support in each designated ideal on X and in each requested
ideal on its piece of X is both necessary and sufficient. The ideals
attached to requests are not required to belong to the original list.
-/

namespace InfinitaryCombinatorics.MADTheory.CommonPositiveFamily
open Set Cardinal SetIdeal Invariants FSigmaRequest

variable {I : Type} {J : I → SetIdeal ℕ} {A : Set (Set ℕ)}
    {X : Set ℕ} {E : Set FSigmaRequest}

theorem positive_iff (h : CommonPositiveFamily J A) {L : SetIdeal ℕ}
    (ad : Admissible L) (fs : FSigma L) (X : Set ℕ) :
    Positive (generatedMod L A) X ↔ (supportMod L A X).Infinite := by
  have eq := (h.active_maximal ad fs).generatedMod_small_iff X
  rw [generatedMod_active,supportMod_active] at eq
  exact not_congr eq

theorem support_iff_many (h : CommonPositiveFamily J A) (pc : pseudoIntersectionNumber = 𝔠)
    (size : #I < 𝔠) (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (few : #E < 𝔠) :
    ((∀ i, (supportMod (J i) A X).Infinite) ∧
      ∀ t ∈ E, (supportMod t.ideal A (t.target ∩ X)).Infinite) ↔
      #{a ∈ A | Solves X E a} = 𝔠 := by
  rw [← h.ready_iff_many pc size ad fs few]
  exact and_congr
    (forall_congr' fun i => (h.positive_iff (ad i) (fs i) X).symm)
    (forall_congr' fun t => forall_congr' fun _ =>
      (h.positive_iff t.ad t.fs (t.target ∩ X)).symm)

/-- With a single designated ideal the literal containment condition
gives complete separability modulo that ideal without pruning A. -/
theorem complete {L : SetIdeal ℕ} (h : CommonPositiveFamily (fun _ : Unit => L) A)
    (ad : Admissible L) (fs : FSigma L) : CompletelySeparableMod L A := by
  refine ⟨h.ordinary.1,h.maximal () ad fs,fun X pos => ?_⟩
  have few : #(∅ : Set FSigmaRequest) < pseudoIntersectionNumber := by
    simpa using aleph0_pos.trans (aleph0_lt_aleph_one.trans_le pseudo_bounds.1)
  obtain ⟨a,m,inc,_⟩ := h.answer X ∅ few ⟨fun _ => pos,fun _ t => t.elim⟩
  exact ⟨a,m,inc⟩

end InfinitaryCombinatorics.MADTheory.CommonPositiveFamily
