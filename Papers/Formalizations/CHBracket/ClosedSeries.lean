import Formalizations.CHBracket.ClosedPart

/-!
# Recursion with a closed coordinate

If another witness can always be added to any countable list while
strengthening the first coordinate, an ω₁-sequence of jointly
compatible first coordinates can be built.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Easton
open Set Cardinal Forcing Cubical
open scoped Classical
noncomputable section

variable {T : Type}

theorem series (p : Closed) (ok : Closed → T → Prop) (pair : T → T → Prop)
    (step : ∀ q ≤ p, ∀ S : Set T, S.Countable → (∀ t ∈ S, ok q t) →
      ∃ r ≤ q, ∃ x, ok r x ∧ ∀ t ∈ S, pair t x)
    (down : ∀ q r t, r ≤ q → ok q t → ok r t) :
    ∃ u : OmegaOne → Closed, Antitone u ∧ ∃ s : OmegaOne → T,
      (∀ i, u i ≤ p ∧ ok (u i) (s i)) ∧ ∀ i j, i < j → pair (s i) (s j) := by
  obtain ⟨q,_,t,_⟩ := step p le_rfl ∅ countable_empty (by simp)
  have : Nonempty (Closed × T) := ⟨(q,t)⟩
  let R (η : OmegaOne) (s : Past η (Closed × T)) (x : Closed × T) :=
    (x.1 ≤ p ∧ ok x.1 x.2) ∧ ∀ i, x.1 ≤ (s i).1 ∧ pair (s i).2 x.2
  have advance (η : OmegaOne) (s) (h : ∀ i : Iio η, R i.val (earlier s i) (s i)) :
      ∃ x, R η s x := by
    have : Countable (Iio η) := (pred_countable η).to_subtype
    have dec : Antitone (fun i => (s i).1) := by
      intro i j l
      rcases l.eq_or_lt with rfl|lt
      · exact le_rfl
      exact ((h j).2 ⟨i.val,lt⟩).1
    obtain ⟨b,l,k⟩ := lower p _ (fun i => (h i).1.1) dec
    let g (i) := (s i).2
    have ha : ∀ x ∈ range g, ok b x := by
      rintro _ ⟨i,rfl⟩
      exact down _ _ _ (k i) (h i).1.2
    obtain ⟨r,u,x,m,v⟩ := step b l (range g) (countable_range g) ha
    exact ⟨(r,x),⟨u.trans l,m⟩,fun i => ⟨u.trans (k i),v _ (mem_range_self i)⟩⟩
  obtain ⟨s,h⟩ := select_history R advance
  refine ⟨fun i => (s i).1,?_,fun i => (s i).2,fun i => (h i).1,
    fun i j l => ((h j).2 ⟨i,l⟩).2⟩
  intro i j l
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  exact ((h j).2 ⟨i,lt⟩).1

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Easton
