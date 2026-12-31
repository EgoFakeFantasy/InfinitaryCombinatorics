import Formalizations.CHBracket.IterationZFC
import Formalizations.CHBracket.MixedModels

/-!
# The same mixed extension has the required continuum

Haoxuan Ye

The remaining coloring assertion uses the very same check map and
the same length. The implication to the two independence conclusions
is a pure transfer from consistency.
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

theorem continuum : A.N.SatisfiesSentence continuumTwo :=
  (A.P.every_generic A.ready.2.1 A.last A.gen A.map).2.2

theorem regular : A.N.IsRegularCardinal (pairing A.map.zfc) (A.e A.length) :=
  (A.P.every_generic A.ready.2.1 A.last A.gen A.map).1

theorem second : A.N.IsHartogsNumber (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) :=
  (A.P.every_generic A.ready.2.1 A.last A.gen A.map).2.1

theorem common_model : A.N.Models common :=
  insert_model (setting_of A.map.zfc A.continuum).native A.continuum

theorem forces_continuum : Witness_d (M := M) continuumTwo A.D A.V :=
  (A.P.unrestricted A.ready.2.1 A.last).2.2

def Colors := AllFinite_d (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e A.length)

theorem colors_goal (c : A.Colors) : A.N.SatisfiesSentence noGoal := by
  obtain ⟨_,bg⟩ := A.P.background A.count A.ready.2.1 A.last A.gen A.map
  refine (both_iff _ _).mpr ⟨A.continuum,(Unordered.finite_at (ZFC.models_zf_l A.map.zfc)).mpr ?_⟩
  rw [at_env _ (A.e A.P.ω)]
  exact (finiteTheorem_sat_l (pairing A.map.zfc) A.map.zfc.1 _).mpr
    ⟨A.e A.P.ω,A.e A.P.X,A.e A.length,bg.1,bg.2.1,bg.2.2.1,c⟩

end Mixed

theorem consistent_continuum (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧ M.Models preparedTheory ∧
      GenericExtension M A.N ∧ A.N.Models common := by
  obtain ⟨M,g,p,⟨A⟩⟩ := consistent_mixed h
  exact ⟨M,A,g,p,A.extension,A.common_model⟩

theorem prepared_continuum : Derives preparedTheory (forceable continuumTwo) := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  intro N n
  have z : N.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  have a := n.2 hasReady (.inl rfl)
  rw [at_env _ N.nonempty.some] at a
  obtain ⟨k,u⟩ := (hasReady_sat_l (pairing z) z.1 _).mp a
  obtain ⟨P⟩ := Alternating.build z u.2.1.2.1.1.1
  obtain ⟨D,V,h⟩ := P.last
  exact (forceable_iff _ z.1).mpr ⟨D,V,(P.unrestricted u.2.1 h).2.2⟩

theorem strong_continuum : Derives strongTheory (forceable continuumTwo) := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  intro N n
  have z : N.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  exact FirstOrderSemantics.sound_l (insert_model z (FirstOrderSemantics.sound_l n strong_preparation))
    prepared_continuum

theorem derive_of_colors (proof : ∀ {M : Structure.{1}} (A : Mixed M), A.Colors) :
    Derives preparedTheory (forceable noGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  have z : N.Models ZFC := ⟨n.1,fun _ t => n.2 _ (.inr t)⟩
  obtain ⟨A⟩ := mixed_of_ready z (n.2 _ (.inl rfl)) count
  refine (forceable_iff _ z.1).mpr ⟨A.D,A.V,witness_of_all z count (A.P.stable A.last).1.order
    ⟨A.P.b,(A.P.stable A.last).1.base⟩ ?_⟩
  intro U gen
  obtain ⟨e,m⟩ := A.P.ground A.last gen
  let B : Mixed N := { A with U := U, gen := gen, e := e, map := m }
  exact B.colors_goal (proof B)

theorem via_colors (proof : ∀ {M : Structure.{1}} (A : Mixed M), A.Colors)
    (h : Consistent strongTheory) : Separation :=
  via_prepared (derive_of_colors proof) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
