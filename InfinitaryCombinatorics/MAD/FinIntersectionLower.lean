import InfinitaryCombinatorics.MAD.FiniteTraceCore
import InfinitaryCombinatorics.Invariants.SplittingCore

/-! The R0 nonsplitting trace argument and its cardinal bound; no AD hypothesis is needed. -/

namespace R0
open Set Cardinal

lemma centered_of_cofinite {T : Set (Set ℕ)} {i : Set ℕ} (hi : i.Infinite)
    (h : ∀ t ∈ T, (i \ t).Finite) : Centered T := by
  intro F hFT hF _
  have hbad : (⋃ t ∈ F, i \ t).Finite :=
    hF.biUnion fun t ht => h t (hFT ht)
  apply (hi.diff hbad).mono
  intro n hn
  simp only [mem_iInter]
  intro t ht
  by_contra hnt
  exact hn.2 (by simp only [mem_iUnion]; exact ⟨t, ht, hn.1, hnt⟩)

/-- The lower-bound argument does not require almost disjointness. -/
theorem finIntersecting_of_nonsplitting_traces {X : Type*} (A : Set (Set X))
    (h : ∀ C : FinSequence X, ¬ Splitting (trace C '' A)) : FinIntersecting A := by
  intro C
  have hn := h C
  unfold Splitting at hn
  push Not at hn
  obtain ⟨i, hi, hn⟩ := hn
  refine ⟨i, hi, centered_of_cofinite hi ?_⟩
  intro t ht
  obtain ⟨htInf, a, ha, rfl⟩ := ht
  have hn' := hn (trace C a) (mem_image_of_mem _ ha)
  have hf : (i \ trace C a).Finite := by
    by_contra hfin
    exact hn' ⟨htInf, hfin⟩
  simpa [diff_inter] using hf

/-- Corral-Rodrigues' lower bound, proved from the definitions. -/
theorem finIntersecting_of_card_lt {X : Type} (A : Set (Set X))
    (hA : #A < splittingNumber) : FinIntersecting A := by
  apply finIntersecting_of_nonsplitting_traces
  intro C hS
  have hle : splittingNumber ≤ #A :=
    (splittingNumber_le hS).trans Cardinal.mk_image_le
  exact (not_le_of_gt hA) hle

lemma splittingNumber_le_of_not_finIntersecting {X : Type} {A : Set (Set X)}
    (hA : ¬ FinIntersecting A) : splittingNumber ≤ #A := by
  apply le_of_not_gt
  intro hlt
  exact hA (finIntersecting_of_card_lt A hlt)

end R0
