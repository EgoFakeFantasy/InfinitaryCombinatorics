import Formalizations.CHBracket.MixedCohen
import Formalizations.CHBracket.StrongWitness

/-!
# Two forceability predictions in one ground theory

The proof works in every enumerated model of the strongly Ramsey
theory. First-order completeness removes the enumeration.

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

/-- The order for each side works simultaneously for all its sentences. -/
theorem uniform_fork (h : M.Models strongTheory) (count : Enumerated M) :
    ∃ B R C D : M.Domain,
      (∀ t, negative t → Witness_d (M := M) t B R) ∧
      (∀ t, positive t → Witness_d (M := M) t C D) ∧
      (∃ V, Generic_d M C D C V) ∧
      ∀ (zf : M.Models ZF) V, Generic_d M C D C V →
        let U := First_generic_d M B R V
        Generic_d M B R B U ∧ (extension_l M zf B R B U).Models negative ∧
          (extension_l M zf C D C V).Models positive := by
  obtain ⟨A,s⟩ := Mixed.strong_of_model h count
  obtain ⟨C,D,⟨r⟩⟩ := A.append
  obtain ⟨p,hp⟩ := r.step.ne
  obtain ⟨f,t⟩ := count
  obtain ⟨V,v,_⟩ := internal_generic_l r.step.result f t hp
    (fun e => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l A.P.z)) C (e ▸ hp))
  refine ⟨A.D,A.V,C,D,A.witness s,r.witness,⟨V,v⟩,fun _ X gen => ?_⟩
  have a := (r.factor gen).1
  exact ⟨a,A.all_negative s _ a,r.positive_model gen⟩

theorem strong_positive : Derives strongTheory (forceable yesGoal) := by
  apply derive_countable (.inr (.zf .extensionality))
  intro N n count
  obtain ⟨A,_⟩ := Mixed.strong_of_model n count
  obtain ⟨C,D,⟨r⟩⟩ := A.append
  exact (forceable_iff _ n.1).mpr ⟨C,D,r.goal⟩

theorem strong_alternatives : Derives strongTheory alternatives := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  intro N n
  exact (both_iff _ _).mpr ⟨FirstOrderSemantics.sound_l n strong_positive,
    FirstOrderSemantics.sound_l n strong_derivation⟩

theorem alternatives_in_zfc : Derives ZFC (implies hasStronglyRamsey alternatives) := by
  apply LargeModels.complete (.zf .extensionality)
  intro N z
  exact (implication_at _ _).mpr fun h =>
    FirstOrderSemantics.sound_l (insert_model z h) strong_alternatives

theorem relative_fork (h : Consistent strongTheory) :
    Consistent (add alternatives strongTheory) ∧ Fork strongTheory ∧ Separation := by
  obtain ⟨G,k,_⟩ := ground (.inr (.zf .extensionality)) h
  have a := FirstOrderSemantics.consistent_l
    (insert_model k (FirstOrderSemantics.sound_l k strong_alternatives))
  exact ⟨a,fork (fun _ p => .inr p) a⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
