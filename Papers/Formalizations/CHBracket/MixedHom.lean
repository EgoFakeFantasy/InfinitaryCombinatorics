import Formalizations.CHBracket.CutRestrictions
import Formalizations.CHBracket.MixedCuts

/-!
# The initial-segment homomorphisms over the actual mixed iteration

The choice of ground and final generic is the same as in the
cardinal-arithmetic calculation. The construction works for every
permitted extra parameter in this one ground.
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

def Homomorphisms : Prop :=
  ∀ x, Light_d (pairing A.P.z) A.length x →
    ∃ T : Cuts.Lifted M A.length A.P.ω, ∃ F, M.mem x T.W.U ∧
      Presentation (pairing A.P.z) A.length A.D A.V A.P.F T.ground.B T.ground.R T.ground.L F ∧
      (∃ V, V_d (pairing A.P.z) A.length V ∧ M.mem V T.W.U) ∧
      ∃ C : T.Tables, ∃ π : Cuts.Hom C.marking,
        (∀ i, M.mem i C.J → ∃ G, π.At i G) ∧
        (∀ d p U V, C.marking.Maps d p → π.Maps U V → C.target.Early A.length U →
          (M.mem d V ↔ M.mem p U)) ∧
        ∀ d p X U V, C.marking.Maps d p → C.source.Value d X →
          C.target.Value p U → π.Maps U V → M.MemberSubset X V

theorem homomorphisms : A.Homomorphisms := by
  intro x t
  obtain ⟨T,F,m,a,v⟩ := A.P.lifted A.ready A.last t
  obtain ⟨C⟩ := T.tables
  obtain ⟨π⟩ := C.hom
  refine ⟨T,F,m,a,v,C,π,?_,fun _ _ _ _ => π.initial C.begin_mem C.identifies,
    fun _ _ _ _ _ => π.inequality⟩
  intro i k
  obtain ⟨_,_,G,_,_,_,g⟩ := π.restriction k
  exact ⟨G,g⟩

end Mixed

theorem consistent_homomorphisms (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧ M.Models preparedTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Homomorphisms := by
  obtain ⟨M,A,s,t,e,r⟩ := consistent_continuum h
  exact ⟨M,A,s,t,e,r,A.homomorphisms⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
