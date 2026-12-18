import CategoryDifference

/-! The Miller and Bartoszyński characterizations of covering and uniformity. -/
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
open InternalRelation WidthCoding

/-- It is enough to transport upper witnesses at each internal
ordinal. The lower part of the minimum is then forced by exclusion. -/
theoremₛ same_minimum {I : kpair_convention_l.Interpretation M} {U V : InternalRelation M}
    (same : ∀ i, M.IsOrdinal i → (U.Upper I i ↔ V.Upper I i)) :
    U.Minimum I k ↔ V.Minimum I k := by
  constructor
  · rintro ⟨card,up,low⟩
    refine ⟨card,(same k card.1).mp up,fun i hi => below_iff.mpr ?_⟩
    exact fun bad => below_iff.mp (low i hi) ((same i (card.1.mem hi)).mpr bad)
  rintro ⟨card,up,low⟩
  refine ⟨card,(same k card.1).mpr up,fun i hi => below_iff.mpr ?_⟩
  exact fun bad => below_iff.mp (low i hi) ((same i (card.1.mem hi)).mp bad)

theoremₛ category_equivalence (hw : M.IsOmega w) (space : Space_d pairs w S N)
    {C : M.Domain → M.Domain → Prop} (diff : ∀ f g, C f g ↔ ¬ Stem.Matches_d M w f g)
    (k : M.Domain) :
    (Non_d pairs w S N k ↔ (functions pairs w C).dual.Minimum pairs k) ∧
    (Cov_d pairs w S N k ↔ (functions pairs w C).Minimum pairs k) := by
  have cv : Cov_d pairs w S N k ↔ (membership M w S N).Minimum pairs k :=
    (minimum_iff (S := membership M w S N) (I := pairs) (a := k)).symm
  exact ⟨(non_iff pairs).trans (same_minimum (fun _ => non_iff_difference Z hw space diff)),
    cv.trans (same_minimum (fun _ => cover_iff_difference Z hw space diff))⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
