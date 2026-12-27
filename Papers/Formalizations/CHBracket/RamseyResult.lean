import Formalizations.CHBracket.RamseyHulls
import Formalizations.CHBracket.Independence

/-!
# The strongly Ramsey version

Author: Haoxuan Ye

The hypothesis quantifies over subsets of κ and actual elementary
embeddings of transitive models. We derive the local closure conditions
before applying the forcing and the YesMetaZFC model argument.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

theorem ramsey_two {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) [OrderBot (Stage κ)]
    {Y : Type} [Nonempty Y] [Finite Y] : BooleanTwo (Stage κ) (B κ) Y := by
  have a := h.hasHulls
  obtain ⟨M⟩ := a.witness
  exact M.two

theorem ramsey_consistent {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (add missing ZFC) := hull_consistent h.hasHulls

theorem ramsey_independence {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Splits (add continuumTwo ZFC) strong ∧ Splits (add notCH ZFC) strong ∧
    Splits ZFC question := hull_independence h.hasHulls

theorem ramsey_undecided {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    ¬ Derives ZFC question ∧ ¬ Derives ZFC (negate question) :=
  (ramsey_independence h).2.2.2.2

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
