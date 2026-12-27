import Formalizations.MeetingMAD.GrammarMax
import InfinitaryCombinatorics.MAD.Ideal

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

/-- The exact universal transfer property for the Katětov down-cone of
the checked square ideal. A single actual MAD family is sufficient. -/
def SquareConeMAD (A : Set (Set ℕ)) : Prop :=
  MAD A ∧ ∀ (Z : Type) (J : SetIdeal Z), Katetov J squareIdeal → ¬Katetov (generatedIdeal A) J

theorem squareConeMAD_iff (A : Set (Set ℕ)) :
    SquareConeMAD A ↔ MAD A ∧ ¬Katetov (generatedIdeal A) squareIdeal := by
  constructor
  · rintro ⟨hA,h⟩
    exact ⟨hA,h SquarePoint squareIdeal (by exact ⟨id,fun S hs => hs⟩)⟩
  · rintro ⟨hA,h⟩
    exact ⟨hA,fun Z J hj ha => h (ha.trans hj)⟩

theorem squareConeMAD_all_grammar (A : Set (Set ℕ)) (hA : SquareConeMAD A)
    (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D) :
    ¬Katetov (generatedIdeal A) (grammarIdeal g height D res) :=
  hA.2 _ _ (grammarIdeal_katetov_square g height D res hD)

/-- Finite union closure on a proper deterministic complete-prefix
carrier supplies the reserve law itself; there is no additional
combinatorial source hypothesis in this version of the transfer. -/
theorem squareConeMAD_all_grammar_of_union (A : Set (Set ℕ)) (hA : SquareConeMAD A)
    (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hD : GrammarPositive g height D)
    (hunion : ∀ B C : Bank BoxTuple, (∀ n, B n ⊆ D n) → (∀ n, C n ⊆ D n) →
      GrammarSmall g height B → GrammarSmall g height C → GrammarSmall g height (fun n => B n ∪ C n)) :
    ∃ res : GrammarReserve g, ¬Katetov (generatedIdeal A) (grammarIdeal g height D res) := by
  let res := grammarReserve_of_union g height D hD hunion
  exact ⟨res,squareConeMAD_all_grammar A hA g height D res hD⟩

end Formalizations.MeetingMAD