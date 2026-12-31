import Formalizations.CHBracket.RelativeSupply
import Formalizations.CHBracket.SyntacticTransfer

/-!
# A syntactic relative consistency result for the source hypothesis

The same possibly nonstandard model witnesses both consistency statements.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}

open Cubical.Ramsey.Axiomatization Cubical.Ramsey.Relative

abbrev countableTheory := add hasSupply ZFC

theorem reduce_source (z : M.Models ZFC) (m : M.SatisfiesSentence hasStronglyRamsey) :
    M.SatisfiesSentence hasSupply := by
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
  rw [at_env _ M.nonempty.some] at m ⊢
  obtain ⟨k,h⟩ := (hasStrong_sat_l _ z.1 _).mp m
  exact (hasSupply_sat_l I z.1 _).mpr ⟨k,weaken z (rich z h)⟩

theorem derive_supply : Derives strongTheory hasSupply := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  intro N n
  exact reduce_source ⟨n.1,fun _ a => n.2 _ (.inr a)⟩ (n.2 _ (.inl rfl))

theorem consistent_supply (h : Consistent strongTheory) : Consistent countableTheory := by
  obtain ⟨N,n,_⟩ := ground (.inr (.zf .extensionality)) h
  have z : N.Models ZFC := ⟨n.1,fun _ a => n.2 _ (.inr a)⟩
  exact FirstOrderSemantics.consistent_l (insert_model z (FirstOrderSemantics.sound_l n derive_supply))

theorem via_supply (d : Derives countableTheory (forceable noGoal)) (h : Consistent strongTheory) :
    Separation :=
  transfer_of_derivation (fun _ k => .inr k) d (consistent_supply h)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
