import Formalizations.CHBracket.TailFronts
import Formalizations.CHBracket.GradedReduction

/-!
# A reduction with no further fusion or state-space assumptions

The remaining selection statement asks for open labels and finite
configurations of ground representatives for the two selected colors.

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

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

end Mixed

open Axiomatization Axiomatization.Inside

def FiniteSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M) (K L : M.Domain),
    Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
      ∀ {d c} (t : A.Setup d c), t.Closed →
        ∀ g : t.GradingData, t.Coded g →
          ∀ (P : t.Product) {H}, P.Complete H → P.FiniteFronts g H K L

theorem graded_of_finite (u : FiniteSelection) : GradedSelection := by
  intro M A s K L b
  have zf' := ZFC.models_zf_l A.P.z
  refine ⟨A.P.ω,⟨A.length,s.1.1.1,A.P.omega_lt A.ready.2.1,
    ZF.exists_inclusionInjection zf' _ (fun _ x => x)⟩,?_⟩
  intro d c t _ l g h P H v
  exact P.has_fronts h (u A K L b t l g h P v)

theorem derive_finite (u : FiniteSelection) : Derives strongTheory (forceable noGoal) :=
  derive_graded (graded_of_finite u)

theorem via_finite (u : FiniteSelection) (h : Consistent strongTheory) : Separation :=
  via_graded (graded_of_finite u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
