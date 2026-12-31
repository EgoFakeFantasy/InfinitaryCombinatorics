import Formalizations.CHBracket.CutJoin
import Formalizations.CHBracket.MixedPalette
import Formalizations.CHBracket.QuotientSquare

/-! # Amalgamation for the precise presentations of the two copies -/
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

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

theorem amalgamation : t.T.ground.Combines ∧ t.T.first.Combines ∧ t.T.second.Combines := by
  have h := Cuts.Presentation.combines (π := t.T.ground) A.last t.repr
  exact ⟨h,t.T.combines h⟩

theorem join_over {i p q a b u : M.Domain} (ik : M.mem i t.T.κ₁)
    (hp : t.T.first.Has p) (hq : t.T.first.Has q)
    (ap : t.T.first.Cut i p a) (bq : t.T.first.Cut i q b)
    (hu : t.T.first.Level i u) (g : t.T.first.Join a b u) :
    ∃ r, t.T.first.Has r ∧ t.T.first.Cut i r u ∧ t.T.first.Join p q r ∧
      t.T.first.Meet r a p ∧ t.T.first.Meet r b q :=
  t.T.first.join_over t.amalgamation.2.1 ik hp hq ap bq hu g

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
