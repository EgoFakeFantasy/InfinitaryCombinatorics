import Formalizations.MeetingMAD.Core
import Mathlib.Data.Finset.Card

namespace Formalizations.MeetingMAD

open Set
universe u
variable {α : Type u}

/-- Cardinal width within a finite ambient block, including for nonadmissible
input sets (so the rank is globally monotone). -/
noncomputable def width (D : Finset α) (A : Set α) : ℕ := by
  classical
  exact (D.filter (· ∈ A)).card

theorem width_mono (D : Finset α) : Monotone (width D) := by
  classical
  intro A B h
  exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩)

theorem width_all (D : Finset α) : width D (↑D : Set α) = D.card := by
  classical
  unfold width
  congr 1
  ext x
  simp

theorem width_compl (D : Finset α) (A : Set α) :
    width D ((↑D : Set α) \ A) + width D A = D.card := by
  classical
  have he : width D ((↑D : Set α) \ A) =
      (D.filter (fun x => x ∉ A)).card := by
    unfold width
    apply congrArg Finset.card
    ext x
    simp
  rw [he]
  have h := Finset.card_filter_add_card_filter_not (s := D) (p := (· ∈ A))
  have hA : width D A = (D.filter (· ∈ A)).card := by
    unfold width
    apply congrArg Finset.card
    ext x
    simp
  rw [hA]
  omega

theorem width_insert (D : Finset α) (A : Set α) {x : α}
    (hx : x ∈ D) (hnot : x ∉ A) :
    width D (insert x A) = width D A + 1 := by
  classical
  have hEq : width D (insert x A) = (insert x (D.filter (· ∈ A))).card := by
    unfold width
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, Set.mem_insert_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hy,rfl | hy'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy,hy'⟩
    · rintro (rfl | ⟨hy,hy'⟩)
      · exact ⟨hx,Or.inl rfl⟩
      · exact ⟨hy,Or.inr hy'⟩
  rw [hEq, Finset.card_insert_of_notMem]
  · congr 1
  · simp [hnot]

/-- Pure finite collapse at arity one. The threshold drops by one at each
derivative, and the complement has sufficient cardinality. -/
theorem width_derivative_collapse (D : Finset α) (c : ℕ → ℕ)
    (hD : ∀ j ≤ c 0 + 1, c 0 + c j < D.card) :
    c (c 0 + 1) < width D (derivative (↑D) (width D) c (c 0 + 1) ∅) := by
  classical
  have aux : ∀ j ≤ c 0 + 1, ∀ A : Set α,
      c 0 + 1 - j ≤ width D A →
      c j < width D (derivative (↑D) (width D) c j A) := by
    intro j
    induction j with
    | zero =>
      intro hj A hA
      change c 0 < width D A
      omega
    | succ j ih =>
      intro hj A hA
      by_cases hlarge : c 0 + 1 - j ≤ width D A
      · have hall : (↑D : Set α) ⊆ derivative (↑D) (width D) c (j+1) A := by
          intro x hx
          refine ⟨hx, ih (by omega) _ ?_⟩
          exact le_trans hlarge (width_mono D (subset_insert x A))
        have hw := width_mono D hall
        rw [width_all] at hw
        have hb := hD (j+1) hj
        omega
      · have hdif : ((↑D : Set α) \ A) ⊆ derivative (↑D) (width D) c (j+1) A := by
          intro x hx
          refine ⟨hx.1,ih (by omega) _ ?_⟩
          rw [width_insert D A hx.1 hx.2]
          omega
        have hw := width_mono D hdif
        have hsum := width_compl D A
        have hb := hD (j+1) hj
        omega
  exact aux (c 0 + 1) le_rfl ∅ (by simp)

/-- The preceding finite computation applies uniformly to any bank whose
ambient finite widths grow arbitrarily large on late rows. -/
theorem width_no_survival (D : ℕ → Finset α) (c : ℕ → ℕ)
    (hg : ∀ K N : ℕ, ∃ n ≥ N, K < (D n).card) :
    ¬ EmptySurvives (fun n => (↑(D n) : Set α)) (fun n => width (D n)) c := by
  classical
  intro hs
  obtain ⟨N,hN⟩ := hs (c 0 + 1)
  let M := (Finset.range (c 0 + 2)).sup (fun j => c 0 + c j)
  obtain ⟨n,hn,hbig⟩ := hg M N
  have hD : ∀ j ≤ c 0 + 1, c 0 + c j < (D n).card := by
    intro j hj
    exact lt_of_le_of_lt (Finset.le_sup (f := fun j => c 0 + c j)
      (Finset.mem_range.mpr (by omega))) hbig
  exact (not_lt_of_ge (hN n hn)) (width_derivative_collapse (D n) c hD)

theorem width_directed_escape (D : ℕ → Finset α)
    (hg : ∀ K N : ℕ, ∃ n ≥ N, K < (D n).card) :
    DirectedEscape (fun n => ↑(D n)) (fun n => width (D n)) := by
  apply directedEscape_of_no_survival (fun n => width_mono (D n))
  · intro K N
    obtain ⟨n,hn,hk⟩ := hg K N
    exact ⟨n,hn, by change K < width (D n) (↑(D n)); rw [width_all]; exact hk⟩
  · exact fun c => width_no_survival D c hg

end Formalizations.MeetingMAD