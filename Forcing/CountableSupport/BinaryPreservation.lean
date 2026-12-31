import MadTraceValue
import BinaryTrace
import CategoryMiller
import StemDifference
import WeakIteration

/-! Sacks and Silver preservation over arbitrary countable support histories. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


open RowQuotient

namespace BinaryTree

noncomputable def splitSchema : BinarySchema 0 :=
  {code := closedₛ omegaSplit_m (.bound 1) .newest}

noncomputable def keepsSplitting (θ : UnarySchema 2) : Sentence :=
  CheckedLaw.atStages θ splitSchema true

theoremₛ derives_split (test : BinarySchema 1)
    (full : TreeFactor.Full.{0} test) (spec : Presents.{0} test) :
    Derives ZFC (keepsSplitting (TreeFactor.formula test)) := by
  apply CheckedLaw.derives_support _ splitSchema true (fun N _ => OmegaSplit_d N)
    (fun N z η => omegaSplit_sat_l N z.1 η (.bound 1) .newest)
  intro G z enum onto w X b δ F K i D V U hw fam it hd hv gen
  exact Miller.omega_split_all_for z (TreeFactor.ordered test full)
    (presentation test full spec).projections (guides test spec) enum onto hw it fam hd hv gen

end BinaryTree

namespace Sacks

theorem derives_hit_iteration : Derives ZFC (Mad.keepsHit formula) :=
  Mad.derives_hit _ ordered presentation.projections (BinaryTree.guides _ presents)

theorem derives_tight_iteration : Derives ZFC (Mad.keepsTight formula) :=
  Mad.derives_tight _ derives_hit_iteration

theorem derives_splitting_iteration : Derives ZFC (BinaryTree.keepsSplitting formula) :=
  BinaryTree.derives_split test full presents

theorem derives_nonmeager_iteration : Derives ZFC (BaireCategory.keepsNonmeager formula) :=
  BaireCategory.derives_nonmeager _ ordered presentation.projections (BinaryTree.guides _ presents)

theorem tight_one : Definable.Result.{u} formula Mad.tightOne true :=
  Mad.small_tight _ presentation.projections derives_tight_iteration

end Sacks

namespace Silver

theorem derives_hit_iteration : Derives ZFC (Mad.keepsHit formula) :=
  Mad.derives_hit _ ordered presentation.projections (BinaryTree.guides _ presents)

theorem derives_tight_iteration : Derives ZFC (Mad.keepsTight formula) :=
  Mad.derives_tight _ derives_hit_iteration

theorem derives_splitting_iteration : Derives ZFC (BinaryTree.keepsSplitting formula) :=
  BinaryTree.derives_split test full presents

theorem derives_nonmeager_iteration : Derives ZFC (BaireCategory.keepsNonmeager formula) :=
  BaireCategory.derives_nonmeager _ ordered presentation.projections (BinaryTree.guides _ presents)

theorem tight_one : Definable.Result.{u} formula Mad.tightOne true :=
  Mad.small_tight _ presentation.projections derives_tight_iteration

end Silver

end InfinitaryCombinatorics.CountableSupport
