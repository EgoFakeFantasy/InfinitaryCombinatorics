import Formalizations.CHBracket.IndexedOpen
import Formalizations.CHBracket.MixedSelection

/-!
# Graded fronts and reflection from countably closed sources

For each new finite colouring, a single source supplies all grades,
the front construction, and simultaneous reflection for each countable
family of generators. The theorem also covers larger families with
an index in the first ultrapower.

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

open Cuts Cuts.Reading

namespace Mixed
variable (A : Mixed M)

def RankedTests :=
  ∀ d, A.N.mem d (A.e A.P.ω) → (∃ n, A.N.mem n d) →
    ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c →
      ∀ X, Light_d (pairing A.P.z) A.length X →
        ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧ t.Ranked ∧
          (∃ g : t.GradingData, t.Coded g) ∧
          ∀ P : t.Product, ∃ H, P.Transfers H ∧
            (∀ K L, Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
              P.HasFronts H K L) ∧
            (∀ Z, Basic_d (S := A.N) (A.e A.length) P.Q Z →
              A.N.CardinalLessOrEqual (pairing A.map.zfc) Z (A.e A.P.ω) → P.Reflected H Z) ∧
            ∀ Y F, t.T.M₁.Indexed A.length Y F → (∃ i, M.mem i Y) →
              ∀ Z, A.N.MemberSubset Z (A.e Y) → A.SmallFamily Z → P.Reflected H Z

theorem ranked_tests : A.RankedTests := by
  intro d i a c f X l
  obtain ⟨e,rfl,t,k,z,g,u⟩ := A.ranked_setup i a f l
  refine ⟨_,rfl,t,k,z,⟨g,u⟩,fun P => ?_⟩
  obtain ⟨H,m⟩ := P.transfers
  exact ⟨H,m,fun _ _ => P.selection_fronts u m.1,
    fun _ => P.countable_reflection z m.1.1,
    fun _ _ idx ne _ => P.reflected_of_index z m.1.1 idx ne⟩

end Mixed

theorem countable_ranked (h : Consistent countableTheory) :
    ∃ (G : Structure.{1}) (A : Mixed G), G.Models countableTheory ∧
      GenericExtension G A.N ∧ A.N.Models common ∧ A.RankedTests := by
  obtain ⟨G,k,⟨A⟩⟩ := countable_mixed h
  exact ⟨G,A,k,A.extension,A.common_model,A.ranked_tests⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
