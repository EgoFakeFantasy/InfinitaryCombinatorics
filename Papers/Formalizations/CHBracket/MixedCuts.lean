import Formalizations.CHBracket.CutMarking
import Formalizations.CHBracket.MixedContinuum

/-!
# The initial-segment construction over one ground

The choice of the two ultrapowers can be made after fixing the extra
parameter. The ordinal presentation represents the very iteration whose
generic quotient satisfies the continuum equation.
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

def Marked : Prop :=
  ∀ x, Light_d (pairing A.P.z) A.length x →
    ∃ T : Cuts.Lifted M A.length A.P.ω, ∃ F, M.mem x T.W.U ∧
      Presentation (pairing A.P.z) A.length A.D A.V A.P.F T.ground.B T.ground.R T.ground.L F ∧
      (∃ V, V_d (pairing A.P.z) A.length V ∧ M.mem V T.W.U) ∧
      (∀ p, T.ground.Has p ↔ T.first.Level A.length p) ∧
      (∀ p, T.first.Has p ↔ T.second.Level T.κ₁ p) ∧
      (∀ p a, T.first.Has p → T.first.Cut A.length p a → T.second.Cut T.κ₁ (T.σ p) a) ∧
      ∃ C : T.Tables, C.marking.Identifies A.length ∧
        (∀ d, C.source.Has d → C.source.Level T.κ₁ d) ∧
        (∀ p, C.target.Has p → C.target.Level T.κ₁ p)

theorem marked : A.Marked := by
  intro x t
  obtain ⟨T,F,m,a,v⟩ := A.P.lifted A.ready A.last t
  obtain ⟨C⟩ := T.tables
  exact ⟨T,F,m,a,v,T.lower,T.upper,fun _ _ => T.σ_restrict,C,C.identifies,C.terminal⟩

end Mixed

theorem consistent_cuts (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧ M.Models preparedTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Marked := by
  obtain ⟨M,A,s,t,e,r⟩ := consistent_continuum h
  exact ⟨M,A,s,t,e,r,A.marked⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
