import Formalizations.UniversalNull.NamedRelations
import Formalizations.UniversalNull.PackedNames

/-! Writing a table as an actual set of names. The condition on
equal indices permits arbitrary Boolean mixtures in the arguments. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

def SeparatedNames {α : Type*} (f : α → Name B) :=
  ∀ U : Viewer B, Function.Injective (fun i => U.proj (f i))

theorem SeparatedNames.letter (B : Type u) [CompleteBooleanAlgebra B] (J : Type) :
    SeparatedNames (RandomColumn.letter B : J → Name B) := fun U => letter_inj U

theorem SeparatedNames.pair {α β : Type*} {f : α → Name B} {g : β → Name B}
    (a : SeparatedNames f) (b : SeparatedNames g) :
    SeparatedNames (fun i : α × β => namePair (f i.1) (g i.2)) := by
  intro U i j h
  obtain ⟨x,y⟩ := (proj_pair_iff U _ _ _ _).mp h
  exact Prod.ext (a U x) (b U y)

theorem mem_written (f : I → Name B) (w : I → B)
    (h : ∀ U : Viewer B, ∀ i j, U.proj (f i) = U.proj (f j) → U.holds (w i) → U.holds (w j))
    (i : I) : Name.mem (f i) (.mk I f w) = w i := by
  change (⨆ j, w j ⊓ Name.eqv (f i) (f j)) = w i
  refine le_antisymm (iSup_le fun j => Boolean.le_of_points fun U e => ?_)
    (le_iSup_of_le i (by simp))
  rw [U.inf,← U.eq] at e
  exact h U j i e.2.symm e.1

def printRows (f : J → Name B) (w : J → B) : Name B :=
  .mk (ULift.{u} J) (fun i => f i.down) fun i => w i.down

theorem SeparatedNames.row {f : J → Name B} (h : SeparatedNames f) (w : J → B) (j : J) :
    Name.mem (f j) (printRows f w) = w j :=
  mem_written (fun i : ULift.{u} J => f i.down) (fun i => w i.down)
    (fun U i k e => by rw [h U e]; exact id) ⟨j⟩

def gridName {K : Type} (f : J → Name B) (g : K → Name B) (w : J → K → B) : Name B :=
  printRows (fun i : J × K => namePair (f i.1) (g i.2)) (fun i => w i.1 i.2)

theorem grid_read {K : Type} {f : J → Name B} {g : K → Name B}
    (a : SeparatedNames f) (b : SeparatedNames g) (w : J → K → B) (j : J) (k : K) :
    Reads (w j k) (fun U => EdgeRel_d U.model (U.proj (gridName f g w))
      (U.proj (f j)) (U.proj (g k))) := by
  have e : edgeValue (gridName f g w) (f j) (g k) = w j k :=
    (a.pair b).row (fun i => w i.1 i.2) (j,k)
  rw [← e]
  exact edge_read _ _ _

open Classical in
def testGrid {K : Type} (f : J → Name B) (g : K → Name B) (w : J → K → Prop) : Name B :=
  gridName f g (fun i j => if w i j then ⊤ else ⊥)

theorem testGrid_iff {K : Type} {f : J → Name B} {g : K → Name B}
    (a : SeparatedNames f) (b : SeparatedNames g) (w : J → K → Prop) (j : J) (k : K)
    (U : Viewer B) :
    EdgeRel_d U.model (U.proj (testGrid f g w)) (U.proj (f j)) (U.proj (g k)) ↔ w j k := by
  classical
  unfold testGrid
  refine (grid_read a b (fun i j => if w i j then ⊤ else ⊥) j k U).symm.trans ?_
  by_cases c : w j k <;> simp [c]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
