import OldReals
import CategoryDifference
import CategoryExistence
import SlalomNoCohen
import LaverProperty

/-! Covering by ℵ₁ meager sets in the Laver model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

/-- A small family of functions giving pointwise disagreement yields
a small cover of Baire space by meager sets. The countable union and
Baire theorems rule out a smaller cover. -/
theoremₛ cov_one (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (space : Space_d pairs w S N) (cap : M.CardinalLessOrEqual pairs Y k)
    (sep : Narrow.Separate_d pairs w Y) : Cov_d pairs w S N k := by
  refine ⟨one.isCardinal zf pairs,?_,?_⟩
  · have red := incidence_to_difference Z hw space
      (C := fun f g => ¬ Stem.Matches_d M w f g) (fun _ _ => Iff.rfl)
    apply red.upper Z one.1
    refine ⟨Y,cap,sep.1,?_⟩
    intro f ff
    obtain_dep ⟨g,hg,out⟩ := sep.2 f ff
    refine ⟨g,hg,?_⟩
    intro hits
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨i,_,_,x,_,ix,ig⟩ := hits o ho
    exact out i x ix ig
  rintro i hi A ⟨a,ha⟩ cover
  obtain_dep ⟨g,hg⟩ := (one.2 i (one.1.mem hi)).mp hi
  exact small_bounded Z hw (ZF.exists_compositionInjection zf pairs ha hg)
    (cover_unbounded Z hw space cover)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CovOne_d / covOne_m () bound in M using I :=
  ⟪∃ w k S N, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    space_sat_l(w,S,N) ∧ cov_sat_l(w,S,N,k)⟫

noncomputable def covOne : Sentence := ⟨covOne_m,covOne_m_freeClosed⟩

theoremₛ small_cover (θ₀ : UnarySchema 2) (spec : Definable.IsProper.{u} θ₀)
    (keep : Derives ZFC (Narrow.forced θ₀)) :
    Definable.Result.{u} θ₀ covOne true := by
  apply old_reals θ₀ spec Narrow.Separated
  · intro G z _ _ w Y b δ F K i D V U hw old it hd hv gen
    exact Narrow.preserves_separated z θ₀ (Narrow.derives_separated θ₀ keep) hw old it hd hv gen
  intro G z w k Y hw one size sep η
  obtain_dep ⟨S,N,space⟩ := universe_exists z hw
  exact (covOne_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,S,N,hw,one,space,cov_one z hw one space size sep⟩

theoremₛ laver_cover : Definable.Result.{u} Laver.formula covOne true :=
  small_cover _ Laver.presentation.projections Laver.derives_laver_iteration

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
