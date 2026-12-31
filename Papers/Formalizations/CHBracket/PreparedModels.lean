import Formalizations.CHBracket.RelativePrepared
import Formalizations.CHBracket.SupplyModels

/-!
# Consistency with the prepared ground

Both implications between the two ground theories are syntactic.
The strengthened sentence is also checked in the full small-graph
universe and in the common ground of the two generic extensions.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative

abbrev preparedTheory := add hasReady ZFC

theorem derive_ready : Derives countableTheory hasReady := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  intro N n
  have z : N.Models ZFC := ⟨n.1,fun _ a => n.2 _ (.inr a)⟩
  exact (ready_sentence z).mp (n.2 _ (.inl rfl))

theorem strong_preparation : Derives strongTheory hasReady := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  intro N n
  have z : N.Models ZFC := ⟨n.1,fun _ a => n.2 _ (.inr a)⟩
  exact (ready_sentence z).mp (FirstOrderSemantics.sound_l n derive_supply)

theorem consistent_ready_iff : Consistent countableTheory ↔ Consistent preparedTheory := by
  constructor
  · intro h
    obtain ⟨N,n,_⟩ := ground (.inr (.zf .extensionality)) h
    have z : N.Models ZFC := ⟨n.1,fun _ a => n.2 _ (.inr a)⟩
    exact FirstOrderSemantics.consistent_l (insert_model z (FirstOrderSemantics.sound_l n derive_ready))
  intro h
  obtain ⟨N,n,_⟩ := ground (.inr (.zf .extensionality)) h
  have z : N.Models ZFC := ⟨n.1,fun _ a => n.2 _ (.inr a)⟩
  exact FirstOrderSemantics.consistent_l (insert_model z ((ready_sentence z).mpr (n.2 _ (.inl rfl))))

theorem consistent_ready (h : Consistent strongTheory) : Consistent preparedTheory :=
  consistent_ready_iff.mp (consistent_supply h)

theorem prepared_sentence : V.{0}.SatisfiesSentence hasReady ↔
    ∃ κ : Cardinal.{0}, SectionNine κ :=
  (ready_sentence YesMetaZFC.Model.SmallGraph.sg_project_zfc).symm.trans supply_sentence

theorem prepared_extensions (h : SectionNine κ) :
    Extensions (add hasReady (add alternatives countableTheory)) := by
  have z := YesMetaZFC.Model.SmallGraph.sg_project_zfc
  have s := supply_sentence.mpr ⟨κ,h⟩
  exact extensions_of_supply (sectionNine_iff_supply.mp h)
    (insert_model (insert_model (insert_model z s) ((implication_at _ _).mp supply_forces s))
      ((ready_sentence z).mp s))

theorem via_prepared (d : Derives preparedTheory (forceable noGoal)) (h : Consistent strongTheory) :
    Separation :=
  transfer_of_derivation (fun _ k => .inr k) d (consistent_ready h)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
