import Formalizations.CHBracket.MixedGradeSource
import Formalizations.CHBracket.MixedFronts

/-!
# Reduction with the actual graded tables in the source

Haoxuan Ye

The consistency statement ending in graded tests is unconditional.
The derivation of the negative answer still uses the front selection
hypothesis, now only for histories carrying the two coded tables.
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

theorem consistent_graded (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Strong ∧ A.GradedTests ∧
        ∃ K L, SmallSet_d (pairing A.P.z) A.length K ∧ A.GroundTests L ∧
          Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) := by
  obtain ⟨M,A,n,e,c,s,_,b⟩ := consistent_tests h
  exact ⟨M,A,n,e,c,s,A.graded_tests s,b⟩

def GradedSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M), A.Strong →
    ∀ K L, Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
    ∃ X, Light_d (pairing A.P.z) A.length X ∧
      ∀ {d c} (t : A.Setup d c), M.mem X t.T.W.U → t.Closed →
        ∀ g : t.GradingData, t.Coded g →
          ∀ (P : t.Product) {H}, P.Complete H → P.HasFronts H K L

theorem graded_of_fronts (v : FrontSelection) : GradedSelection := by
  intro M A h K L b
  obtain ⟨X,l,u⟩ := v A h K L b
  exact ⟨X,l,fun t x z _ _ => u t x z⟩

theorem Mixed.colors_of_grades (A : Mixed M) (s : A.Strong) (u : GradedSelection) : A.Colors := by
  obtain ⟨K,L,m,g,b⟩ := A.tests
  obtain ⟨X,h,w⟩ := u A s K L b
  apply A.signed_colors m g
  intro d i a c p
  obtain ⟨d',rfl,t,x,z,⟨data,u⟩,P,H,f⟩ := A.graded_tests s d i a c p X h
  exact P.signed_of_fronts z b f.1.1.1 (w t x z data u P f.1.1)

theorem derive_strong_colors (proof : ∀ {M : Structure.{1}} (A : Mixed M), A.Strong → A.Colors) :
    Derives strongTheory (forceable noGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  have z : N.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  obtain ⟨A,s⟩ := Mixed.strong_of_model n count
  refine (forceable_iff _ z.1).mpr ⟨A.D,A.V,witness_of_all z count (A.P.stable A.last).1.order
    ⟨A.P.b,(A.P.stable A.last).1.base⟩ ?_⟩
  intro U gen
  obtain ⟨e,m⟩ := A.P.ground A.last gen
  let B : Mixed N := { A with U := U, gen := gen, e := e, map := m }
  exact B.colors_goal (proof B s)

theorem derive_graded (u : GradedSelection) : Derives strongTheory (forceable noGoal) :=
  derive_strong_colors fun A s => A.colors_of_grades s u

theorem via_graded (u : GradedSelection) (h : Consistent strongTheory) : Separation :=
  transfer_of_derivation (fun _ k => .inr k) (derive_graded u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
