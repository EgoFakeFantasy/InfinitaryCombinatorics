import Formalizations.UniversalNull.TagLists
import Formalizations.UniversalNull.LabelRows

/-! The second label set is allowed to be uncountable. The same
bounded pair-list predicate works over a variable indexing set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {J K : Type} {B : Type u} [CompleteBooleanAlgebra B]

def pairTable (B : Type u) [CompleteBooleanAlgebra B] (g : J → K → J) : Name B :=
  testGrid (fun p : J × K => namePair (letter B p.1) (letter B p.2))
    (letter B) (fun p j => g p.1 p.2 = j)

theorem Viewer.pair_value (U : Viewer B) (g : J → K → J) (i : J) (n : K) (j : J) :
    TernaryRel_d U.model (U.proj (pairTable B g)) (U.proj (letter B i))
      (U.proj (letter B n)) (U.proj (letter B j)) ↔ g i n = j := by
  rw [ternary_proj]
  exact testGrid_iff ((SeparatedNames.letter B J).pair (SeparatedNames.letter B K))
    (SeparatedNames.letter B J) (fun p j => g p.1 p.2 = j) (i,n) j U

theorem Viewer.pair_table (U : Viewer B) {g : J → K → J} (s : PairLists g) :
    LabelRows_d U.model (U.proj (labelsName B K)) (U.proj (labelsName B J))
      (U.proj (pairTable B g)) := by
  constructor
  · revert U
    refine every_label (B := B) J ?_ ?_
    · intro; visible_names
    intro i
    refine every_label (B := B) J ?_ ?_
    · intro; visible_names
    intro j U
    obtain ⟨n,h⟩ := s i j
    exact ⟨_,packet_in U (letter B) n,by rwa [U.pair_value,U.pair_value]⟩
  revert U
  refine every_label (B := B) J ?_ ?_
  · intro; visible_names
  intro i
  refine every_label (B := B) J ?_ ?_
  · intro; visible_names
  intro j
  refine every_label (B := B) J ?_ ?_
  · intro; visible_names
  intro k
  refine every_label (B := B) K ?_ ?_
  · intro; visible_names
  intro n U
  rw [U.pair_value,U.pair_value]
  exact fun h t => congrArg (fun a => U.proj (letter B a)) (h.symm.trans t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
