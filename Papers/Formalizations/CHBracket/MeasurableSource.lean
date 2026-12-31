import Formalizations.CHBracket.HullAmenability
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DiagonalMeasure
import Formalizations.CHBracket.EmbeddingEquivalence
import Formalizations.CHBracket.HullCertificate

/-!
# A measurable cardinal is strongly Ramsey in every model of ZFC

Normalize the original ultrafilter and choose a closed transitive
source for the prescribed subset of κ. The closure requests also give
the trace of the measure. The cardinal stays fixed in this construction.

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

theorem matched (Z : S.Models ZFC) (h : SameSize_d S A B) :
    S.Equinumerous (pairing Z) A B := by
  have zf := ZFC.models_zf_l Z
  obtain ⟨f,a,b⟩ := h
  obtainₛ F, g, e := ⟪x ∈ A ↦ y ∈ B | y ∈ B ∧ link_sat_l(f,x,y)⟫ using (pairing Z)
  case total =>
    intro x m
    obtain ⟨y,p,t,_⟩ := a _ m
    exact ⟨_,p,t⟩
  case unique =>
    rintro x m y z ⟨p,t⟩ ⟨q,d⟩
    obtain ⟨_,_,_,u⟩ := a _ m
    exact (u _ p t).symm.trans (u _ q d)
  refine ⟨F,⟨g,?_⟩,?_⟩
  · intro x z y u v
    obtain ⟨l,t,k⟩ := (e _ _).mp u
    obtain ⟨p,_,q⟩ := (e _ _).mp v
    obtain ⟨_,_,_,i⟩ := b _ t
    exact (i _ l k).symm.trans (i _ p q)
  intro y m
  obtain ⟨x,k,d,_⟩ := b _ m
  exact ⟨x,k,(e _ _).mpr ⟨k,m,d⟩⟩

theorem Scale.start (M : Scale (S := S) κ) : Start_d S κ := by
  obtain ⟨_,⟨x,m⟩,l⟩ := M.hw.isLimitOrdinal M.kp
  exact ⟨⟨M.ord.transitive,fun _ t => (M.ord.mem t).transitive⟩,
    fun a h b => M.card.2 a h (matched M.zfc b),M.ω,M.lt,⟨x,m,m⟩,l⟩

theorem strong_of_normal (M : Scale (S := S) κ) (d : NormalFamily S κ D) :
    StrongAt_d S κ := by
  obtain ⟨L⟩ := layer M
  refine ⟨M.start,fun A m => ?_⟩
  obtain ⟨Q,a,r,h⟩ := slice L (L.rules.both (L.measure_rules D)) m
  obtain ⟨U,u⟩ := KP.intersection_exists_d M.kp Q.U D
  have t : Trace Q D U := ⟨d,u⟩
  exact ⟨Q.U,U,Q.source r,a,t.local_measure h r.2.2.2.2.1⟩

theorem to_strong (Z : S.Models ZFC) (h : Measurable_d (pairing Z) κ) :
    StrongAt_d S κ := by
  let I := pairing Z
  obtain ⟨D,m,f,c,n⟩ := measurable_normal_l I (ZFC.models_zfdc_l Z) h
  have reg := Measurable_d.regular_l I (ZFC.models_zf_l Z) h
  have limit := Measurable_d.strong_limit_l I Z h
  obtain ⟨_,ω,_,hw,b,_⟩ := h
  exact strong_of_normal ⟨Z,ω,hw,b,reg,limit⟩ (D := D) ⟨m,f,c,n⟩

theorem to_embedding (Z : S.Models ZFC) (h : Measurable_d (pairing Z) κ) :
    Embeddings.Gitman_d (pairing Z) κ :=
  Embeddings.of_strong Z (to_strong Z h)

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
