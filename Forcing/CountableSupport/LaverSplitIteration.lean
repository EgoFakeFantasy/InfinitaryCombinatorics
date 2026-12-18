import LaverGuardedSeed
import LaverSplitSentence
import CheckedLaw

/-! Splitting preservation in every countable support Laver iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

private noncomputable def splitSchema : BinarySchema 0 :=
  {code := closedₛ omegaSplit_m (.bound 1) .newest}

noncomputable def keepsSplitting : Sentence := CheckedLaw.atStages formula splitSchema true

/-- Countable support Laver iteration preserves each given
ω-splitting family at every internal stage, with no CH assumption. -/
theoremₛ derives_splitting_iteration : Derives ZFC keepsSplitting := by
  apply CheckedLaw.derives_support formula splitSchema true (fun N _ => OmegaSplit_d N)
    (fun N C η => omegaSplit_sat_l N C.1 η (.bound 1) .newest)
  intro N C enum onto w X b δ F K i D V G hw fam it hd hv gen
  obtain ⟨rule,pr⟩ := rules C hw (Definable.factor C formula presentation.projections (Definable.nilEnv w))
  exact RowQuotient.split_of_adjacent C enum onto hw fam rule pr it hd hv
    (RowQuotient.laver_guarded_seed C enum onto hw it hd hv) gen

/-- The consumer works over an arbitrary ground structure, with
no external countability or well-foundedness hypothesis. -/
theoremₛ preserves_splitting {δ γ V} {G : M.Domain → Prop} (hw : M.IsOmega ω)
    (fam : OmegaSplit_d M ω X)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D G) :
    CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V G :=
  CheckedLaw.preserves_support Z formula splitSchema true (fun N _ => OmegaSplit_d N)
    (fun N C η => omegaSplit_sat_l N C.1 η (.bound 1) .newest)
    derives_splitting_iteration hw fam it hd hv gen

end Laver
end InfinitaryCombinatorics.CountableSupport
