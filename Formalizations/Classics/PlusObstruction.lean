import Formalizations.Classics.Guzman
import InfinitaryCombinatorics.MAD.PlusObstruction

/-!
# A ⁺-Ramsey family omitting three other properties

O. Guzmán, *There is a ⁺-Ramsey MAD family*, Corollary 27
(https://arxiv.org/pdf/1810.08763#page=14). Use the simultaneous
obstruction rather than three unrelated applications of Corollary 25.
-/
namespace InfinitaryCombinatorics.Formalizations.Classics.Guzman

open Set Cardinal MADTheory Forcing Forcing.Sacks

theorem simultaneous_separation (sa : _root_.R0.splittingNumber ≤ almostDisjointnessNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = 𝔠 ∧ CompletelySeparable A ∧ PlusRamsey A ∧
      ByNewReal (generatedIdeal A) ∧ Destroys (generatedIdeal A) (⊤ : Algebra) ∧
        ¬ Laflamme A ∧ ¬ WeaklyTight A := by
  obtain ⟨I,ht,obstruction⟩ := triple_obstruction
  obtain ⟨A,hsmall,ha,size,cs,ram⟩ := in_tall_ideal sa ht
  exact ⟨A,ha,size,cs,ram,obstruction A ha hsmall⟩

end InfinitaryCombinatorics.Formalizations.Classics.Guzman
