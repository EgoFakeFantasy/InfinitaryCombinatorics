import Formalizations.UniversalNull.BoundReading
import Formalizations.UniversalNull.CoverCoding

/-! Any small dominating family would supply persistent fresh members
of the union of its singletons. Capture excludes this. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}
variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]
variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

set_option maxHeartbeats 1400000 in
include c in
theorem WideOrder.no_dom [Nonempty I] (n : EnoughTables s κ) (small : #I ≤ κ) :
    NoDom (Completion (Joint s Ω)) I := by
  intro F B u
  by_contra b
  have room := room_of_cof c.large
  obtain ⟨z,l,m,g⟩ := positive_ordinary_test room b
  obtain ⟨p,v,k,d⟩ := Prep.read_positive room m
  have h : DomList F z := fun x => l.trans (u x)
  exact c.no_high_null (X := oneReal ∘ F) n small d k (fun i => oneReal_cut (F i) z)
    (fun β => Classical.choice (high_bound c.large d h g β))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
