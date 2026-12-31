import Formalizations.CHBracket.ProgramMap
import Formalizations.CHBracket.RelativeSubsets
import Formalizations.CHBracket.EmbeddingMeasure

/-!
# Equivalence of the two strongly Ramsey predicates in ZFC

We keep the source and the coded subset when passing between the
measure and elementary embedding witnesses. The equivalence is proved
per cardinal, including in nonstandard models.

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

namespace Embeddings
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B a b c d e g h i j k m n p q r s t x y z : S.Domain}

theorem map_of_power {W : Frame (S := S) κ} (H : Power W.single) (hw : S.IsOmega w) :
    ∃ J, Map_d (pairing W.zfc) w κ W.U H.U J := by
  obtain ⟨J,u⟩ := H.coded
  obtain ⟨c,R,m⟩ := Programs.membership_code W.zfc ⟨_,W.K.property⟩
  obtain ⟨d,T,t⟩ := Programs.membership_code W.zfc ⟨_,(H.j W.K).property⟩
  refine ⟨J,H.tr,⟨c,R,d,T,m,t,Programs.elementary H u hw m t⟩,?_,
    ⟨_,u.2 W.K,H.moves⟩,fun _ b => H.same_subsets b⟩
  intro i hi
  have e := u.2 ⟨i,W.small hi⟩
  rwa [H.fixes hi] at e

theorem of_strong (Z : S.Models ZFC) (h : StrongAt_d S κ) : Gitman_d (pairing Z) κ := by
  have z := ZFC.models_zf_l Z
  obtain ⟨w,hw⟩ := ZF.exists_omega z
  refine ⟨h.1,w,hw,fun A sub => ?_⟩
  obtain ⟨W,u⟩ := choose_source Z h sub
  have hc : OmegaClosed_d (S := S) W.U w := W.short _ (uncountable z h.1 hw)
  let H := W.single.power hw (W.single_meets hw hc)
  obtain ⟨J,t⟩ := map_of_power H hw
  exact ⟨W.U,H.U,J,W.src,u,t⟩

theorem gitman_iff (Z : S.Models ZFC) : Gitman_d (pairing Z) κ ↔ StrongAt_d S κ :=
  ⟨to_strong Z,of_strong Z⟩

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Equivalent_d / equivalent_m () bound in S using I :=
  ⟪∀ k, gitman_sat_l(k) ↔ strongAt_sat_l(k)⟫

def equivalence : Sentence := ⟨equivalent_m,equivalent_m_freeClosed⟩

theorem derive_equivalence : Derives ZFC equivalence := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro M z
  rw [Object.at_env _ M.nonempty.some]
  exact (equivalent_sat_l (pairing z) z.1 _).mpr fun _ => gitman_iff z

theorem embedding_of_strong (Z : S.Models ZFC) (a : S.SatisfiesSentence hasStronglyRamsey) :
    S.SatisfiesSentence hasEmbedding := by
  obtain ⟨κ,k⟩ := (hasStrong_sat_l S Z.1 _).mp ((Object.at_env _ S.nonempty.some).mp a)
  exact (Object.at_env _ S.nonempty.some).mpr
    ((hasGitman_sat_l (pairing Z) Z.1 _).mpr ⟨κ,of_strong Z k⟩)

theorem derive_embedding : Derives ZFC (Object.implies hasStronglyRamsey hasEmbedding) := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro N z
  exact (Object.implication_at _ _).mpr (embedding_of_strong z)

end Embeddings
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
