import Formalizations.CHBracket.MeasurableSource

/-!
# ZFC derives both large cardinal implications

The measurable hypothesis is the same first-order sentence used by
the original measurable formalization. Both strongly Ramsey conclusions
are obtained at the original cardinal.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G N X Y V W P C O
  a b c d e f g h i j k m n p q s t u v x y z η μ χ δ ν α β γ : S.Domain}

open Embeddings

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Reduction_d / fromMeasurable_m () bound in S using I :=
  ⟪∀ k, measurable_sat_l(k) → (strongAt_sat_l(k) ∧ gitman_sat_l(k))⟫

def fromMeasurable : Sentence := ⟨fromMeasurable_m,fromMeasurable_m_freeClosed⟩

theorem derive_pointwise : Derives ZFC fromMeasurable := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro N z
  rw [Object.at_env _ N.nonempty.some]
  exact (fromMeasurable_sat_l (pairing z) z.1 _).mpr fun _ m =>
    ⟨Measurables.to_strong z m,to_embedding z m⟩

theorem witnesses (z : S.Models ZFC) (h : S.SatisfiesSentence Native.hasMeasure) :
    S.SatisfiesSentence hasStronglyRamsey ∧ S.SatisfiesSentence hasEmbedding := by
  obtain ⟨k,m⟩ := (Native.hasMeasure_sat_l (pairing z) z.1 _).mp
    ((Object.at_env _ S.nonempty.some).mp h)
  have s : S.SatisfiesSentence hasStronglyRamsey :=
    (Object.at_env _ S.nonempty.some).mpr
      ((hasStrong_sat_l S z.1 _).mpr ⟨k,Measurables.to_strong z m⟩)
  exact ⟨s,embedding_of_strong z s⟩

theorem derive_strong : Derives ZFC (Object.implies Native.hasMeasure hasStronglyRamsey) := by
  apply Object.LargeModels.complete (.zf .extensionality)
  exact fun _ z => (Object.implication_at _ _).mpr fun h => (witnesses z h).1

theorem derive_gitman : Derives ZFC (Object.implies Native.hasMeasure hasEmbedding) := by
  apply Object.LargeModels.complete (.zf .extensionality)
  exact fun _ z => (Object.implication_at _ _).mpr fun h => (witnesses z h).2

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
