import InfinitaryCombinatorics.Forcing.Boolean.Minima

/-! Reading finite subsets of a family of names. Finiteness is required
only of the checked bound. The elements and their labels may be mixed. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

namespace Point
variable (U : Point B) {I J : Type}

theorem finite_join [Finite J] (b : J → B) :
    U.holds (⨆ j, b j) ↔ ∃ j, U.holds (b j) := by
  classical
  let := Fintype.ofFinite J
  have aux (s : Finset J) : U.holds (⨆ j ∈ s, b j) ↔ ∃ j ∈ s, U.holds (b j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih => rw [Finset.iSup_insert,U.sup,ih]; simp
  simpa using aux Finset.univ

theorem finite_meet [Finite J] (b : J → B) :
    U.holds (⨅ j, b j) ↔ ∀ j, U.holds (b j) := by
  apply not_iff_not.mp
  rw [← U.compl,compl_iInf,U.finite_join]
  simp

theorem finite_mem [Finite J] (g : J → Name B) (a : U.model.Domain) :
    U.model.mem a (U.proj (family g)) ↔ ∃ j, a = U.proj (g j) := by
  obtain ⟨x,rfl⟩ := U.onto a
  rw [U.mem,mem_family,U.finite_join]
  exact exists_congr fun _ => (U.eq _ _).symm

theorem num_cases (n : ℕ) (a : U.model.Domain) :
    U.model.mem a (U.proj (num n)) ↔ ∃ i : Fin n, a = U.proj (num i.val) := by
  induction n with
  | zero => simp [U.empty_num]
  | succ n ih =>
    rw [num,U.succ_name,ih]
    constructor
    · rintro (⟨i,e⟩|e)
      · exact ⟨i.castSucc,e⟩
      · exact ⟨Fin.last n,U.extensional.eq_of_same_members _ _ e⟩
    · rintro ⟨i,rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h|h
      · exact Or.inl ⟨⟨_,h⟩,rfl⟩
      · rw [h]
        exact Or.inr (fun _ => Iff.rfl)

theorem num_as_family (n : ℕ) :
    U.proj (num n) = U.proj (family fun i : Fin n => num i.val) := by
  apply U.extensional.eq_of_same_members
  intro a
  rw [U.num_cases,U.finite_mem]

/-- Finite meets distribute over arbitrary joins. No countable
distributivity is involved. -/
theorem finite_choice [Finite J] [Nonempty I] (q : J → I → B)
    (h : ∀ j, U.holds (⨆ i, q j i)) : U.holds (⨆ f : J → I, ⨅ j, q j (f j)) := by
  classical
  let := Fintype.ofFinite J
  have aux (s : Finset J) : U.holds (⨆ f : J → I, ⨅ j ∈ s, q j (f j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      apply U.mono ((U.inf _ _).mpr ⟨h a,ih⟩)
      rw [iSup_inf_eq]
      refine iSup_le fun i => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun f => le_iSup_of_le (Function.update f a i) ?_
      rw [Finset.iInf_insert,Function.update_self]
      refine inf_le_inf_left _ (le_iInf fun j => le_iInf fun hj => ?_)
      rw [Function.update_of_ne (show j ≠ a from fun e => ha (e ▸ hj))]
      exact iInf₂_le j hj
  simpa using aux Finset.univ

end Point
end InfinitaryCombinatorics.Forcing.Boolean
