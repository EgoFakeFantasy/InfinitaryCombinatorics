import Formalizations.CHBracket.FusionLift
import Formalizations.CHBracket.MixedGradeSource
import Formalizations.CHBracket.FusionRecursion

/-!
# Fusion in the ground model of the graded tests

Haoxuan Ye

The quantifier over sequences in each of the three fusion statements
is interpreted in M. The passage to new sequences of tail conditions
in the generic extension is a separate problem.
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

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

structure Fusing (g : t.GradingData) : Prop where
  support : t.T.ground.Counted A.P.ω
  support₁ : t.T.first.Counted A.P.ω
  support₂ : t.T.second.Counted A.P.ω
  base : g.source.Fusion
  first : g.first.Fusion
  second : g.second.Fusion

theorem fusing {g : t.GradingData} (h : t.Coded g) : t.Fusing g := by
  have u := (t.history h).counted t.T.wk
  have v : g.source.Fusion :=
    (t.history h).fusion A.count A.ready.2.1.2.1.isLimitOrdinal t.T.wk
  exact ⟨u,t.T.counted₁ u,t.T.counted₂ u,v,g.fusion₁ v,g.fusion₂ v⟩

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
