import Formalizations.CHBracket.SeriesRange

/-!
# The filter formulation of Holy and Schlicht

Definitions 2.2 and 2.11 of *A hierarchy of Ramsey-like cardinals*.
A filter here only has the finite intersection property with
intersections of size κ. No closure under intersection is presupposed.
For weak amenability we need just the case with a given surjection.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

def filteredPart (F : Set (Set (Stage κ))) (A : Z) :=
  ZFSet.sep (fun z => ∃ S ∈ F, subsetCode S = z) A

structure NormalFamily (X : Z) (κ : Cardinal.{0}) where
  F : Set (Set (Stage κ))
  many : ∀ (n : ℕ) (v : Fin n → Set (Stage κ)), (∀ i, v i ∈ F) → #(⋂ i, v i) = κ
  decides : ∀ A, subsetCode A ∈ X → A ∈ F ∨ Aᶜ ∈ F
  diagonal : ∀ v, seriesCode v ∈ X → (∀ i, v i ∈ F) → {j | ∀ i < j, j ∈ v i} ∈ F
  amenable : ∀ A ∈ X, indexedIn κ X A → filteredPart F A ∈ X

namespace NormalFamily
variable {X : Z} (d : NormalFamily X κ)

theorem size {A : Set (Stage κ)} (a : A ∈ d.F) : #A = κ := by
  have e : (⋂ _ : Fin 1, A) = A := by
    ext x
    rw [mem_iInter]
    exact ⟨fun t => t 0,fun t _ => t⟩
  have t := d.many 1 (fun _ => A) fun _ => a
  rwa [e] at t

theorem two {A B : Set (Stage κ)} (a : A ∈ d.F) (b : B ∈ d.F) : #↥(A ∩ B) = κ := by
  let f : Fin 2 → Set (Stage κ) := ![A,B]
  have e : (⋂ i, f i) = A ∩ B := by
    ext x
    rw [mem_iInter]
    exact ⟨fun t => ⟨t 0,t 1⟩,fun t i => by fin_cases i <;> [exact t.1;exact t.2]⟩
  rw [← e]
  exact d.many 2 f (by intro i;fin_cases i <;> [exact a;exact b])

variable (u : ℵ₀ < κ)
include u

theorem proper : ∅ ∉ d.F := by
  intro p
  obtain ⟨_,h⟩ := mk_ne_zero_iff.mp ((d.size p).trans_ne (aleph0_pos.trans u).ne')
  exact h

theorem free (i : Stage κ) : {i} ∉ d.F := by
  intro t
  exact (one_le_aleph0.trans_lt u).ne ((mk_singleton _).symm.trans (d.size t))

theorem upward {A B : Set (Stage κ)} (a : A ∈ d.F) (b : subsetCode B ∈ X) (s : A ⊆ B) : B ∈ d.F := by
  refine (d.decides B b).resolve_right fun bad => ?_
  obtain ⟨i,hi⟩ := mk_ne_zero_iff.mp ((d.two a bad).trans_ne (aleph0_pos.trans u).ne')
  exact hi.2 (s hi.1)

theorem intersect {A B : Set (Stage κ)} (a : A ∈ d.F) (b : B ∈ d.F) (c : subsetCode (A ∩ B) ∈ X) :
    A ∩ B ∈ d.F := by
  refine (d.decides _ c).resolve_right fun bad => ?_
  let f : Fin 3 → Set (Stage κ) := ![A,B,(A ∩ B)ᶜ]
  have t := d.many 3 f (by intro i;fin_cases i <;> [exact a;exact b;exact bad])
  obtain ⟨x,hx⟩ := mk_ne_zero_iff.mp (t.trans_ne (aleph0_pos.trans u).ne')
  have m := mem_iInter.mp hx
  exact (show x ∉ A ∩ B from m 2) ⟨m 0,m 1⟩

end NormalFamily

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
