import InfinitaryCombinatorics.MAD.HistoryChoices

/-!
# From set choices to answers depending on earlier answers

A question has a type of answers and a class of index sets for each
answer. One deterministic choice of answer from a successful set makes
all earlier replies recoverable from the earlier sets. The choice on
unsuccessful sets is used only to define questions on every history.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Invariants Cardinal
universe u v

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
    {Q : Type u} {R : Q → Type v} {J : SetIdeal ℕ} {A : Set (Set ℕ)}

/-- The returned transcript works on every common pseudointersection.
Neither uniqueness of answers nor continuity of the question rule is needed. -/
theorem compile_set_questions (ask : ∀ i : I, (Iio i → (Σ q, R q)) → Q)
    (test : ∀ q, R q → Set (Set ℕ)) (total : ∀ q, Nonempty (R q))
    (down : ∀ q r, ∀ s ∈ test q r, ∀ t, AlmostSubset t s → t ∈ test q r) :
    ∃ D : SetQuestions I, (∀ i h, ∃ q, D i h = {s | ∃ r, s ∈ test q r}) ∧
      ∀ f : I → Set ℕ, (∀ i, f i ∈ D i (fun j => f j.val)) →
        ∃ a : I → (Σ q, R q), ∀ S, (∀ i, AlmostSubset S (f i)) →
          ∀ i, (a i).1 = ask i (fun j => a j.val) ∧ S ∈ test (a i).1 (a i).2 := by
  classical
  let reply (q : Q) (s : Set ℕ) :=
    if e : ∃ r, s ∈ test q r then e.choose else Classical.choice (total q)
  have valid (q : Q) (s : Set ℕ) (e : ∃ r, s ∈ test q r) : s ∈ test q (reply q s) := by
    unfold reply
    rw [dite_eq_left e]
    exact e.choose_spec
  let play (f : I → Set ℕ) : I → (Σ q, R q) := wellFounded_lt.fix fun i prev =>
    let q := ask i (fun j => prev j.val j.property)
    ⟨q,reply q (f i)⟩
  have step (f : I → Set ℕ) (i : I) :
      play f i =
        let q := ask i (fun j => play f j.val)
        (⟨q,reply q (f i)⟩ : Σ q, R q) := WellFounded.fix_eq _ _ _
  have agree (f g : I → Set ℕ) (k : I) :
      (∀ j ≤ k, f j = g j) → play f k = play g k := by
    refine wellFounded_lt.induction
      (C := fun i => (∀ j ≤ i, f j = g j) → play f i = play g i) k ?_
    intro i ih same
    have prev : (fun j : Iio i => play f j.val) = (fun j => play g j.val) :=
      funext fun j => ih j.val j.property (fun l le => same l (le.trans j.property.le))
    rw [step f i,step g i,prev,same i le_rfl]
  let extend (i : I) (h : Iio i → Set ℕ) (j : I) := if lt : j < i then h ⟨j,lt⟩ else ∅
  let label (i : I) (h : Iio i → Set ℕ) := ask i (fun j => play (extend i h) j.val)
  refine ⟨fun i h => {s | ∃ r, s ∈ test (label i h) r},
    fun i h => ⟨label i h,rfl⟩,fun f mem => ⟨play f,fun S below i => ?_⟩⟩
  have eq : label i (fun j => f j.val) = ask i (fun j => play f j.val) := by
    apply congrArg (ask i)
    funext j
    apply agree
    intro l le
    exact dite_eq_left (le.trans_lt j.property)
  have ok : ∃ r, f i ∈ test (label i (fun j => f j.val)) r := mem i
  rw [eq] at ok
  rw [step f i]
  exact ⟨rfl,down _ _ _ (valid _ _ ok) _ (below i)⟩

theorem OrthogonalSelection.answers (sel : OrthogonalSelection J A I) (hj : Admissible J)
    (ask : ∀ i : I, (Iio i → (Σ q, R q)) → Q)
    (test : ∀ q, R q → Set (Set ℕ)) (total : ∀ q, Nonempty (R q))
    (down : ∀ q r, ∀ s ∈ test q r, ∀ t, AlmostSubset t s → t ∈ test q r)
    (ok : ∀ q, EscapesExtensions J A {s | ∃ r, s ∈ test q r}) :
    ∃ S : Set ℕ, Positive J S ∧ (∀ a ∈ A, (S ∩ a).Finite) ∧
      ∃ a : I → (Σ q, R q), ∀ i, (a i).1 = ask i (fun j => a j.val) ∧
        S ∈ test (a i).1 (a i).2 := by
  obtain ⟨D,labels,readout⟩ := compile_set_questions ask test total down
  have esc (i) (h) : EscapesExtensions J A (D i h) := by
    obtain ⟨q,eq⟩ := labels i h
    exact eq.symm ▸ ok q
  obtain ⟨f,mem,S,pos,thin,below⟩ := sel.run hj D esc
  obtain ⟨a,success⟩ := readout f mem
  exact ⟨S,pos,thin,a,success S below⟩

/-- The positive-domain conclusion does not require the generators to
be few. The cardinal bound is on the order of questions alone. -/
theorem ADMod.positive_answers_of_lt_p (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) {Y : Set ℕ} (hy : Positive (generatedMod J A) Y)
    (size : #I < pseudoIntersectionNumber)
    (ask : ∀ i : I, (Iio i → (Σ q, R q)) → Q)
    (test : ∀ q, R q → Set (Set ℕ)) (total : ∀ q, Nonempty (R q))
    (down : ∀ q r, ∀ s ∈ test q r, ∀ t, AlmostSubset t s → t ∈ test q r)
    (ok : ∀ q, EscapesExtensions J A {s | ∃ r, s ∈ test q r}) :
    ∃ S ⊆ Y, Positive (generatedMod J A) S ∧
      ∃ a : I → (Σ q, R q), ∀ i, (a i).1 = ask i (fun j => a j.val) ∧
        S ∈ test (a i).1 (a i).2 := by
  obtain ⟨D,labels,readout⟩ := compile_set_questions ask test total down
  have esc (i) (h) : EscapesExtensions J A (D i h) := by
    obtain ⟨q,eq⟩ := labels i h
    exact eq.symm ▸ ok q
  obtain ⟨f,mem,S,sub,pos,below⟩ := ha.select_extensions_of_lt_p hj hf hy size D esc
  obtain ⟨a,success⟩ := readout f mem
  exact ⟨S,sub,pos,a,success S below⟩

end InfinitaryCombinatorics.MADTheory
