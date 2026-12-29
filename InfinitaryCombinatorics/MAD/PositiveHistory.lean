import InfinitaryCombinatorics.MAD.ModuloSmallPseudo

/-!
# Selecting from adaptive dense families on a positive domain

At each stage the permissible choices may depend on all earlier
choices. A separate decreasing sequence of positive refinements
keeps the transcript compatible with a common pseudointersection.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {I : Type} [LinearOrder I] {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ}

/-- A question at stage i can use the selected sets from all earlier stages. -/
abbrev SetQuestions (I : Type) [LinearOrder I] :=
  ∀ i : I, (Iio i → Set ℕ) → Set (Set ℕ)

private theorem centered_of_almost_chain (hj : Admissible J) (hy : Positive J Y)
    (U : I → Set ℕ) (sub : ∀ i, U i ⊆ Y) (pos : ∀ i, Positive J (U i))
    (down : ∀ i j, j < i → AlmostSubset (U i) (U j)) :
    ∀ s : Set I, s.Finite → Positive J {k ∈ Y | ∀ i ∈ s, k ∈ U i} := by
  intro s fin
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simpa using hy
  obtain ⟨i,_,top⟩ := Set.exists_max_image s id fin ne
  apply (pos i).mono_almost hj
  apply almostSubset_finite_constraints (sub i) fin
  intro j hj'
  rcases (show j ≤ i from top j hj').eq_or_lt with rfl | lt
  · exact AlmostSubset.refl _
  · exact down i j lt

/-- The options need only be predense within the prescribed positive set.
There is no size restriction on the family of generators or on the
number of possible histories. -/
theorem ADMod.select_dense_of_lt_p [WellFoundedLT I] (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (hy : Positive (generatedMod J A) Y)
    (size : #I < pseudoIntersectionNumber) (D : SetQuestions I)
    (dense : ∀ i h, ∀ B ⊆ Y, Positive (generatedMod J A) B →
      ∃ d ∈ D i h, Positive (generatedMod J A) (d ∩ B)) :
    ∃ f : I → Set ℕ, (∀ i, f i ∈ D i (fun j => f j.val)) ∧
      ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ ∀ i, AlmostSubset Z (f i) := by
  classical
  have hl := generatedMod_admissible (A := A) hj
    (fun sm => hy ((generatedMod J A).subset_small sm fun _ _ => trivial))
  let Good (i : I) (h : Iio i → Set ℕ × Set ℕ) (w : Set ℕ × Set ℕ) :=
    w.1 ∈ D i (fun j => (h j).1) ∧ w.2 ⊆ Y ∧ Positive (generatedMod J A) w.2 ∧
      w.2 ⊆ w.1 ∧ ∀ j, AlmostSubset w.2 (h j).2
  let step (i : I) (h : Iio i → Set ℕ × Set ℕ) :=
    if ok : ∃ w, Good i h w then ok.choose else (∅,∅)
  let W : I → Set ℕ × Set ℕ := wellFounded_lt.fix fun i prev =>
    step i (fun j => prev j.val j.property)
  let Valid (i : I) := Good i (fun j => W j.val) (W i)
  have correct (i : I) : Valid i := by
    refine wellFounded_lt.induction (C := Valid) i ?_
    intro k ih
    let U (j : Iio k) := (W j.val).2
    have center := centered_of_almost_chain hl hy U
      (fun j => (ih j.val j.property).2.1) (fun j => (ih j.val j.property).2.2.1)
      (fun j l lt => (ih j.val j.property).2.2.2.2 ⟨l.val,lt⟩)
    have less : #(Iio k) < pseudoIntersectionNumber :=
      (show #(Iio k) ≤ #I from mk_le_of_injective Subtype.val_injective).trans_lt size
    obtain ⟨B,sub,pos,below⟩ := ha.positive_pseudo_of_lt_p hj hf less U center
    obtain ⟨d,mem,hit⟩ := dense k (fun j => (W j.val).1) B sub pos
    have ex : ∃ w, Good k (fun j => W j.val) w :=
      ⟨(d,d ∩ B),mem,inter_subset_right.trans sub,hit,inter_subset_left,
        fun j => (almostSubset_of_subset inter_subset_right).trans (below j)⟩
    have eq : W k = step k (fun j => W j.val) := WellFounded.fix_eq _ _ _
    change Good k (fun j => W j.val) (W k)
    rw [eq]
    unfold step
    rw [dite_eq_left ex]
    exact ex.choose_spec
  let U (i : I) := (W i).2
  have center := centered_of_almost_chain hl hy U
    (fun i => (correct i).2.1) (fun i => (correct i).2.2.1)
    (fun i j lt => (correct i).2.2.2.2 ⟨j,lt⟩)
  obtain ⟨Z,sub,pos,below⟩ := ha.positive_pseudo_of_lt_p hj hf size U center
  exact ⟨fun i => (W i).1,fun i => (correct i).1,Z,sub,pos,
    fun i => (below i).trans (almostSubset_of_subset (correct i).2.2.2.1)⟩

end InfinitaryCombinatorics.MADTheory
