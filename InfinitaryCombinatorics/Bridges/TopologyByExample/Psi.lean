/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified for InfinitaryCombinatorics, Lean 4.30. See docs/TopologyByExample.md.
-/
import InfinitaryCombinatorics.Bridges.TopologyByExample.MAD

namespace InfinitaryCombinatorics.TBE
open Set Cardinal
variable {A : Set (Set ℕ)}

inductive PsiSpace (A : Set (Set ℕ))
  | nat (n : ℕ)
  | point (a : A)

def PsiSpace.Open (U : Set (PsiSpace A)) : Prop :=
  ∀ a : A, PsiSpace.point a ∈ U → (a.val \ PsiSpace.nat ⁻¹' U).Finite

def PsiSpace.sumEquiv (A : Set (Set ℕ)) : PsiSpace A ≃ ℕ ⊕ A where
  toFun
    | .nat n => Sum.inl n
    | .point a => Sum.inr a
  invFun
    | .inl n => .nat n
    | .inr a => .point a
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

def Splits (s a : Set ℕ) : Prop := (a ∩ s).Infinite ∧ (a \ s).Infinite
def IsSplitting (S : Set (Set ℕ)) : Prop :=
  ∀ a : Set ℕ, a.Infinite → ∃ s ∈ S, Splits s a

noncomputable def splittingNumber : Cardinal :=
  sInf {κ | ∃ S : Set (Set ℕ), IsSplitting S ∧ #S = κ}

theorem splitting_eq : splittingNumber = R0.splittingNumber := rfl

/-- A finite maximal family is a genuine boundary case of the translation. -/
theorem singleton_maximal :
    IsMaximalAlmostDisjointFamily ({Set.univ} : Set (Set ℕ)) ∧
      ¬ MAD ({Set.univ} : Set (Set ℕ)) := by
  refine ⟨⟨⟨?_,?_⟩,fun s hs => ⟨Set.univ,rfl,by simpa using hs⟩⟩,
    fun h => h.1.1 (finite_singleton _)⟩
  · intro a ha
    rw [show a = Set.univ from ha]
    exact infinite_univ
  · intro a ha b hb hn
    exact (hn ((show a = Set.univ from ha).trans (show b = Set.univ from hb).symm)).elim

end InfinitaryCombinatorics.TBE
