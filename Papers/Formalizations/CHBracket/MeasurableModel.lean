import Formalizations.CHBracket.Residues
import Formalizations.CHBracket.ObjectCardinal

/-!
# Countermodels from local measures and from measurability

All subsets and all colours in the object sentence range over the
Boolean model. The large cardinal hypothesis lives in the ambient
Lean universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

theorem hull_truth {κ : Cardinal.{0}} [HasHulls κ] [OrderBot (Stage κ)] (M : Hull κ) :
    sentence (B κ) missing = ⊤ :=
  missing_top M.large (iteration_continuum M) (iteration_next M) M.bracket

theorem hull_consistent {κ : Cardinal.{0}} (h : HasHulls κ) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert missing ZFC) := by
  obtain ⟨M⟩ := h.witness
  let := M.botStructure
  exact iteration_consistent_of_bracket M M.bracket

theorem iteration_truth {κ : Cardinal.{0}} [OrderBot (Stage κ)] (M : MeasureAt κ) :
    sentence (B κ) missing = ⊤ := by
  have := M.hasHulls
  exact hull_truth M.hull

/-- ZFC with continuum ℵ₂ and no countable full-spectrum colouring. -/
theorem measurable_consistent {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert missing ZFC) := by
  obtain ⟨M⟩ := h
  exact hull_consistent M.hasHulls

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
