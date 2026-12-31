import Formalizations.CHBracket.MixedGroundTests
import Formalizations.CHBracket.MixedOpenTests

/-!
# The residual selection statement after the ground tests and the final step

The combinatorial input now concerns two partial sign tables on a
countable set, with one target for each of at most aleph-one many
infinite subsets. No generic for a later coordinate appears in that
input.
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

theorem consistent_tests (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Strong ∧ A.OpenTests ∧
        ∃ K L, SmallSet_d (pairing A.P.z) A.length K ∧ A.GroundTests L ∧
          Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) := by
  obtain ⟨M,A,n,e,c,s,u⟩ := consistent_open_tests h
  exact ⟨M,A,n,e,c,s,u,A.tests⟩

def SignedSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M), A.Strong →
    ∀ K L, Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
    ∃ X, Light_d (pairing A.P.z) A.length X ∧
      ∀ {d c} (t : A.Setup d c), M.mem X t.T.W.U → t.Closed →
        ∀ (P : t.Product) {H}, P.Readings H → A.Signed K L c (A.e d)

theorem Mixed.colors_of_signed (A : Mixed M) (s : A.Strong) (u : SignedSelection) :
    A.Colors := by
  obtain ⟨K,L,m,g,b⟩ := A.tests
  obtain ⟨X,h,w⟩ := u A s K L b
  apply A.signed_colors m g
  intro d i a c p
  obtain ⟨d',rfl,t,x,h,P,H,f⟩ := A.open_tests s d i a c p X h
  exact w t x h P f

theorem derive_signed (u : SignedSelection) : Derives strongTheory (forceable noGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  have z : N.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  obtain ⟨A,s⟩ := Mixed.strong_of_model n count
  refine (forceable_iff _ z.1).mpr ⟨A.D,A.V,witness_of_all z count (A.P.stable A.last).1.order
    ⟨A.P.b,(A.P.stable A.last).1.base⟩ ?_⟩
  intro U gen
  obtain ⟨e,m⟩ := A.P.ground A.last gen
  let B : Mixed N := { A with U := U, gen := gen, e := e, map := m }
  exact B.colors_goal (B.colors_of_signed s u)

theorem via_signed (u : SignedSelection) (h : Consistent strongTheory) : Separation :=
  transfer_of_derivation (fun _ k => .inr k) (derive_signed u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
