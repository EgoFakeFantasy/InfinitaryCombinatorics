import InfinitaryCombinatorics.InnerModel.Lists.InaccessibleFailure
import InfinitaryCombinatorics.InnerModel.Lists.PredicateConsequences
import InfinitaryCombinatorics.InnerModel.Lists.PredicateInaccessible

/-! # Every bounded-predicate universe sees the successor as inaccessible -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


theoremₛ inaccessible_failure (C : M.Models ZFC) :
    InaccessibleFailureLaw (ZF.modelsKP (ZFC.models_zf_l C)) := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  intro w χ μ ν bad
  have law := (weakDichotomy_iff Z).mp (FirstOrderSemantics.sound_l C weakDichotomy_derives)
  have lim := badGuess_limit C law bad
  apply inaccessible_at C bad lim
  obtain_dep ⟨hw,wc,cc,next,_⟩ := bad
  have cm := (next.2 χ cc.1).mpr (subset_le C (fun _ m => m))
  have wm := next.1.transitive χ cm w wc
  intro i im A rel
  have card := ((show M.IsHartogsNumber I μ χ from next).isCardinal Z I)
  exact predicate_strong Z hw wm card im rel (lim i im A rel)

theoremₛ inaccessibleFailure_derives : Derives ZFC inaccessibleFailure := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  exact (inaccessibleFailure_iff (ZFC.models_zf_l C)).mpr (inaccessible_failure C)


end InfinitaryCombinatorics.DoddJensen.Guessing
