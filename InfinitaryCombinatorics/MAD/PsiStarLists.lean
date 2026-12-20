import InfinitaryCombinatorics.MAD.PsiStarRows

/-! # Finite selections from a single list

Given a cofinal list of indices for the countable support of a table,
truncate the list at a variable finite width. Conversely replace each
selected isolated point by one row containing it, whenever possible.
This works for both tests and does not use any cardinal arithmetic.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars
open Set Cardinal
variable {A : Set (Set ℕ)} {d : Test}

def ListHit (f : A → ℕ → ℕ) (p : ℕ → A) (g : ℕ → ℕ) (i : A) (n : ℕ) : Prop :=
  ∃ x ∈ row f n i, x < g n ∨ ∃ k < g n, x ∈ row f n (p k)

theorem countable_rows (T : Table A) :
    #(⋃ n, (T n : Set A)) ≤ ℵ₀ :=
  mk_le_aleph0_iff.mpr (countable_iUnion fun n => (T n).finite_toSet.countable)

theorem list_width {p : ℕ → A} {S : Finset A} (sub : (S : Set A) ⊆ range p) :
    ∃ b : ℕ, ∀ i ∈ S, ∃ k < b, p k = i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨k, e⟩ := sub (Finset.mem_insert_self i S)
    obtain ⟨b, h⟩ := ih (fun _ m => sub (Finset.mem_insert_of_mem m))
    refine ⟨max k b + 1, ?_⟩
    intro a m
    rcases Finset.mem_insert.mp m with rfl | m
    · exact ⟨k, Nat.lt_succ_of_le (le_max_left _ _), e⟩
    obtain ⟨j, lt, h⟩ := h a m
    exact ⟨j, Nat.lt_succ_of_le (lt.le.trans (le_max_right _ _)), h⟩

theorem widths_of_rows {T : Table A} {p : ℕ → A} {f : A → ℕ → ℕ}
    (sub : (⋃ n, (T n : Set A)) ⊆ range p)
    (hit : ∀ a, Hit d fun n => ∃ b ∈ T n, (row f n a ∩ row f n b).Nonempty) :
    ∃ g, ∀ a, Hit d (ListHit f p g a) := by
  choose g size using fun n => list_width (p := p) (S := T n) (fun _ m => sub (mem_iUnion.mpr ⟨n, m⟩))
  refine ⟨g, fun a => (hit a).mono ?_⟩
  rintro n ⟨b, m, x, xa, xb⟩
  obtain ⟨k, kg, rfl⟩ := size n b m
  exact ⟨x, xa, Or.inr ⟨k, kg, xb⟩⟩

theorem rows_of_widths {f : A → ℕ → ℕ} {p : ℕ → A} {g : ℕ → ℕ}
    (ok : ∀ i, Hit d (ListHit f p g i)) :
    ∃ T : Table A, ∀ a, Hit d fun n => ∃ b ∈ T n, (row f n a ∩ row f n b).Nonempty := by
  classical
  have select (n x : ℕ) : ∃ j : A, (∃ i, x ∈ row f n i) → x ∈ row f n j := by
    by_cases h : ∃ i, x ∈ row f n i
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    exact ⟨p 0, fun e => (h e).elim⟩
  choose q pick using select
  refine ⟨fun n => (Finset.range (g n)).image (q n) ∪ (Finset.range (g n)).image p,
    fun a => (ok a).mono ?_⟩
  rintro n ⟨x, xa, lt | ⟨k, lt, other⟩⟩
  · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem (q n) (Finset.mem_range.mpr lt)),
      x, xa, pick n x ⟨a, xa⟩⟩
  exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_range.mpr lt)),
    x, xa, other⟩

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
