import InfinitaryCombinatorics.PCF.FiniteColumnThinning
import InfinitaryCombinatorics.PCF.RowCofinality

/-!
# Finite histories of row constraints

At a fixed finite stage, imposing one more spectral bound preserves
small cofinal families. Every uncountable test set still contains an
infinite row satisfying all the bounds imposed so far.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal

universe u
variable {X : Type u} {a : ℕ → X → Cardinal.{u}} {κ : Cardinal.{u}}

/-- A countable row passing the first `n` spectral tests. -/
def RowHistory (a : ℕ → X → Cardinal.{u}) (κ : Cardinal.{u}) (n : ℕ) : Set (Set X) :=
  {v : Set X | v.Countable ∧ ∀ j < n, v ∈ GoodRows (a j) κ}

theorem rowHistory_succ (a : ℕ → X → Cardinal.{u}) (κ : Cardinal.{u}) (n : ℕ) :
    RowHistory a κ (n + 1) = RowHistory a κ n ∩ GoodRows (a n) κ := by
  ext v
  constructor
  · rintro ⟨hc,hv⟩
    exact ⟨⟨hc,fun j hj => hv j (Nat.lt_succ_of_lt hj)⟩,hv n (Nat.lt_succ_self n)⟩
  rintro ⟨⟨hc,hv⟩,last⟩
  refine ⟨hc,fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
  · exact hv j lt
  exact last

theorem QuietThrough.row_history (h : QuietThrough κ) (size : #X ≤ ℵ₁)
    (hr : ∀ j i, (a j i).IsRegular) (large : ∀ j i, ℵ₁ < a j i) (n : ℕ) :
    RowCofinal (RowHistory a κ n) := by
  have down (j : ℕ) : ∀ v ∈ GoodRows (a j) κ, ∀ w ⊆ v, w ∈ GoodRows (a j) κ :=
    fun _ hv _ sub => ⟨hv.1.mono sub,fun τ hw => hv.2 τ (hw.mono sub)⟩
  induction n with
  | zero =>
    simpa [RowHistory] using small_countable_rows (s := (univ : Set X))
      (by rw [mk_univ]; exact size)
  | succ n ih =>
    rw [rowHistory_succ]
    exact ih.inter (h.good_rows size (hr n) (large n))
      (fun v hv w sub => ⟨hv.1.mono sub,fun j hj => down j v (hv.2 j hj) w sub⟩) (down n)

/-- Thin for the last constraint before applying the induction hypothesis.
Every countable subrow of the thinned set then passes the last test. -/
theorem QuietThrough.thin_history (h : QuietThrough κ)
    (hr : ∀ j i, (a j i).IsRegular) (large : ∀ j i, ℵ₁ < a j i)
    (bound : ∀ j i, a j i ≤ κ) (n : ℕ) {S : Set X} (many : ¬ S.Countable) :
    ∃ v ⊆ S, v.Infinite ∧ v ∈ RowHistory a κ n := by
  induction n generalizing S with
  | zero =>
    obtain ⟨v,sub,hc,inf⟩ :=
      (show S.Infinite from fun fin => many fin.countable).exists_subset_countable_infinite
    exact ⟨v,sub,inf,hc,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨T,sub,ht,good⟩ := h.single_column_on (r := a n) S many (hr n) (large n) (bound n)
    obtain ⟨v,inc,inf,hv⟩ := ih (S := T) ht
    rw [rowHistory_succ]
    exact ⟨v,inc.trans sub,inf,hv,hv.1,fun τ w => good τ ⟨v,inc,hv.1.le_aleph0,w⟩⟩

end InfinitaryCombinatorics.PCF
