import Formalizations.CHBracket.StrongRelative

/-!
# One poset for all conclusions of the counterexample

The poset depends on the ground. It is fixed before the choice of
a sentence, the generic filter, the palette and the coloring.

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

/-- Any generic for this very same mixed iteration yields the counterexample. -/
theorem Mixed.all_negative (A : Mixed M) (s : A.Strong) (U : M.Domain → Prop)
    (gen : Generic_d M A.D A.V A.D U) :
    (extension_l M (ZFC.models_zf_l A.P.z) A.D A.V A.D U).Models negative := by
  obtain ⟨e,m⟩ := A.P.ground A.last gen
  let B : Mixed M := { A with U := U, gen := gen, e := e, map := m }
  exact B.negative_model s

theorem Mixed.predict (A : Mixed M) (s : A.Strong) (t : Sentence)
    (proof : ∀ N : Structure.{1}, N.Models negative → N.SatisfiesSentence t) :
    Witness_d (M := M) t A.D A.V :=
  witness_of_all A.P.z A.count (A.P.stable A.last).1.order
    ⟨A.P.b,(A.P.stable A.last).1.base⟩ (fun U gen => proof _ (A.all_negative s U gen))

theorem Mixed.witness (A : Mixed M) (s : A.Strong) (t : Sentence) (h : negative t) :
    Witness_d (M := M) t A.D A.V :=
  A.predict s t fun _ n => n.2 t h

theorem uniform_negative (h : Consistent strongTheory) :
    ∃ G : Structure.{1}, Enumerated G ∧ G.Models strongTheory ∧
      ∃ B R : G.Domain, (∀ t, negative t → Witness_d (M := G) t B R) ∧
        (∃ U, Generic_d G B R B U) ∧
        ∀ (zf : G.Models ZF) U, Generic_d G B R B U →
          (extension_l G zf B R B U).Models negative := by
  obtain ⟨G,k,e⟩ := ground (.inr (.zf .extensionality)) h
  obtain ⟨A,s⟩ := Mixed.strong_of_model k e
  exact ⟨G,e,k,A.D,A.V,A.witness s,⟨_,A.gen⟩,fun _ => A.all_negative s⟩

/-- A single sentence records the strengthened, sharp counterexample. -/
def counterGoal := both noGoal (both Unordered.binary
  (both Unordered.missingClass (both (negate Unordered.strong) (negate Unordered.question))))

theorem counter_iff :
    M.Models negative ↔ M.Models ZFC ∧ M.SatisfiesSentence counterGoal := by
  rw [counterGoal,both_iff,both_iff,both_iff,both_iff]
  refine ⟨fun m => ⟨(negative_iff.mp m).1,(negative_iff.mp m).2,?_,?_,?_,?_⟩,
    fun m => negative_iff.mpr ⟨m.1,m.2.1⟩⟩
  · exact m.2 _ (.inr (.inr (.inl rfl)))
  · exact m.2 _ (.inr (.inl rfl))
  · exact m.2 _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  exact m.2 _ (.inl rfl)

theorem strong_counter : Derives strongTheory (forceable counterGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  obtain ⟨A,s⟩ := Mixed.strong_of_model n count
  exact (forceable_iff _ n.1).mpr ⟨_,_,A.predict s _ fun _ m => (counter_iff.mp m).2⟩

theorem counter_in_zfc : Derives ZFC (implies hasStronglyRamsey (forceable counterGoal)) := by
  apply LargeModels.complete (.zf .extensionality)
  intro N z
  exact (implication_at _ _).mpr fun h => FirstOrderSemantics.sound_l (insert_model z h) strong_counter

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
