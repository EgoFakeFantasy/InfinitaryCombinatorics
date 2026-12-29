import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Representatives in families of large sets

The recursion used for saturation of MAD families also applies to
arbitrary sets in a common universe. No regularity is required.
-/

namespace InfinitaryCombinatorics
open Set Cardinal
universe u

/-- Each set has at least as many elements as there are requests. -/
theorem distinct_representatives {I X : Type u} (D : I → Set X) (h : ∀ i, #I ≤ #(D i)) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ D i := by
  classical
  obtain ⟨_, _, ord⟩ := exists_ord_eq_type_lt I
  have pick (i : I) (v : ∀ j, j < i → X) :
      ∃ x ∈ D i, ∀ j hj, v j hj ≠ x := by
    let past := range (fun j : Iio i => v j.val j.property)
    have sm : #past < #(D i) := (mk_range_le.trans_lt (mk_Iio_lt i ord)).trans_le (h i)
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp
      (show ¬ D i ⊆ past from fun inc => sm.not_ge (mk_le_mk_of_subset inc))
    exact ⟨x, hx, fun j hj eq => hn ⟨⟨j, hj⟩, eq⟩⟩
  let f : I → X := wellFounded_lt.fix (fun i v => (pick i v).choose)
  have ok (i) : f i ∈ D i ∧ ∀ j, j < i → f j ≠ f i := by
    have eq : f i = (pick i (fun j _ => f j)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (pick i (fun j _ => f j)).choose_spec
  refine ⟨f, ?_, fun i => (ok i).1⟩
  intro i j eq
  rcases lt_trichotomy i j with less | same | more
  · exact ((ok j).2 _ less eq).elim
  · exact same
  · exact ((ok i).2 _ more eq.symm).elim

end InfinitaryCombinatorics
