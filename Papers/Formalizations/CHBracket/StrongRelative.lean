import Formalizations.CHBracket.MixedSelection
import Formalizations.CHBracket.GradedReduction

/-!
# Relative consistency from a strongly Ramsey cardinal

All stages of graded selection take place inside the mixed
extension. The forcing derivation is a theorem of the ground
theory. Only its consistency is assumed for the separation result.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

theorem graded_selection : GradedSelection := by
  intro M A s K L base
  have zf' := ZFC.models_zf_l A.P.z
  refine ⟨A.P.ω,⟨A.length,s.1.1.1,A.P.omega_lt A.ready.2.1,
    ZF.exists_inclusionInjection zf' _ (fun _ m => m)⟩,?_⟩
  intro d c t _ _ g u P H e
  exact P.selection_fronts u e base

/-- In every mixed extension the finite partition conclusion holds. -/
theorem Mixed.strong_colors (A : Mixed M) (s : A.Strong) : A.Colors :=
  A.colors_of_grades s graded_selection

theorem Mixed.negative_model (A : Mixed M) (s : A.Strong) : A.N.Models negative :=
  negative_iff.mpr ⟨A.map.zfc,A.colors_goal (A.strong_colors s)⟩

/-- The ground theory derives an existential set-forcing prediction. -/
theorem strong_derivation : Derives strongTheory (forceable noGoal) :=
  derive_graded graded_selection

/-- A countable ground for the negative side, with its actual generic extension. -/
theorem relative_extension (h : Consistent strongTheory) :
    ∃ G N : Structure.{1}, Enumerated G ∧ G.Models strongTheory ∧
      GenericExtension G N ∧ N.Models negative := by
  obtain ⟨G,k,e⟩ := ground (.inr (.zf .extensionality)) h
  obtain ⟨A,s⟩ := Mixed.strong_of_model k e
  exact ⟨G,A.N,e,k,A.extension,A.negative_model s⟩

/-- Pure syntactic relative consistency, with the continuum fixed on both sides. -/
theorem strong_relative (h : Consistent strongTheory) : Separation :=
  via_graded graded_selection h

theorem relative_independence (h : Consistent strongTheory) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question :=
  strong_relative h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
