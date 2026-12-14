import InfinitaryCombinatorics.Forcing.MadBoundingCriterion
import InfinitaryCombinatorics.Forcing.SacksMaster
import InfinitaryCombinatorics.Forcing.SacksCodes
import InfinitaryCombinatorics.Forcing.SacksReading
import InfinitaryCombinatorics.Forcing.RandomReal
import InfinitaryCombinatorics.Forcing.RandomBounding

/-!
# A single non-⁺-Ramsey witness for Sacks and random forcing

Apply the proper bounding construction to two different completions.
The same MAD survives each one-step forcing. This is not an assertion
about a product, an iteration, or the preservation of a stronger property.
-/
namespace InfinitaryCombinatorics.Forcing.MadBounding
open Invariants Set Cardinal MADTheory

theorem two_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {P Q : Type} [Preorder P] [Nonempty P] [Preorder Q] [Nonempty Q]
    (pp : ProperOnClub P) (sp : #P ≤ 𝔠) (bp : OmegaBounding (Completion P))
    (pq : ProperOnClub Q) (sq : #Q ≤ 𝔠) (bq : OmegaBounding (Completion Q)) :
    ∃ A, MAD A ∧ ¬ PlusRamsey A ∧ Survives (Completion P) A ∧
      Survives (Completion Q) A := by
  obtain ⟨D,ne,sz,good,test⟩ := requests pp sp bp
  obtain ⟨E,_,sz',good',test'⟩ := requests pq sq bq
  have small : #(D ∪ E : Set _) ≤ 𝔠 :=
    (mk_union_le _ _).trans ((add_le_add sz sz').trans_eq (add_eq_self aleph0_le_continuum))
  obtain ⟨A,hA,ad,cl,all⟩ := run ch (ne.mono subset_union_left) small
    (fun g m => m.elim (good g) (good' g))
  have survive := test A (fun _ h => all _ (Or.inl h))
  have mad := survive.mad ad
  exact ⟨A,mad,failure mad hA cl,survive,test' A (fun _ h => all _ (Or.inr h))⟩

theorem sacks_random_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ ¬ PlusRamsey A ∧ Survives Sacks.Algebra A ∧
      Survives Random.Algebra A :=
  two_ch ch Sacks.properOnClub Sacks.size Sacks.bounding
    (Random.ccc Cichon.law).properOnClub (Random.size Cichon.law) (Random.bounding Cichon.law)

end InfinitaryCombinatorics.Forcing.MadBounding
