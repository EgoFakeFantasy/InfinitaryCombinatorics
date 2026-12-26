import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Ground
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength

/-! # Cardinal and cofinality transfer for the check embedding

For a Hartogs successor it suffices to preserve that successor as
a cardinal. A cofinal sequence of preserved regular length gives the
exact new cofinality. Length ω is dealt with directly in ZF.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v

namespace Ground
variable {M : Structure.{u}} {N : Structure.{v}}
variable (C : M.Models ZFC) (D : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "W" => ZFC.models_zf_l D
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
variable (j : Ground M N)
variable {w a d t : M.Domain}

theoremₛ infinite_down (hw : M.IsOmega w) (h : N.IsInfiniteCardinal J (j.val w) (j.val a)) :
    M.IsInfiniteCardinal I w a := by
  have ca := j.cardinal_down C D h.1
  refine ⟨ca,?_⟩
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) ca.1 with e | wa | aw
  · exact e ▸ subset_le C (fun _ m => m)
  · exact subset_le C (ca.1.transitive w wa)
  exact (ZF.cardinal_not_le_member_l J W (ZF.omega_cardinal_l J W (j.omega C D hw))
    (j.mem.mpr aw) h.2).elim

theoremₛ hartogs (ca : M.IsCardinal I a) (next : M.IsHartogsNumber I t a)
    (ct : N.IsCardinal J (j.val t)) : N.IsHartogsNumber J (j.val t) (j.val a) := by
  have at' := (next.2 a ca.1).mpr (subset_le C (fun _ m => m))
  refine ⟨ct.1,?_⟩
  intro b bo
  constructor
  · intro m
    obtain_dep ⟨c,ch,rfl⟩ := (j.full t b).mp m
    exact j.le C D ((next.2 c (next.1.mem ch)).mp ch)
  intro le
  have no := ZF.cardinal_not_le_member_l J W ct (j.mem.mpr at')
  rcases KP.ordinal_trichotomy_l l bo ct.1 with e | lt | gt
  · exact (no (e ▸ le)).elim
  · exact lt
  exact (no (transLE D (subset_le D (bo.transitive _ gt)) le)).elim

theoremₛ cofinality (hw : M.IsOmega w) (cf : M.IsCofinality I d a)
    (keep : M.mem w d → N.IsRegularCardinal J (j.val d)) :
    N.IsCofinality J (j.val d) (j.val a) := by
  obtain_dep ⟨f,seq⟩ := cf.hasCofinalSequence
  have seq' := image_cofinal_sequence_l Z W j.val j.inj j.full seq
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) cf.1.1 with e | wd | dw
  · subst d
    exact (ZF.cf_omega_iff_l J W (j.omega C D hw)).mpr ⟨_,seq'⟩
  · exact cf_regular_length_l J D (keep wd) seq'
  have sub := hw.subset_limitOrdinal k (cf.isRegularCardinal Z I).isLimitOrdinal
  exact (KP.mem_irrefl_d k d (sub d dw)).elim

end Ground
end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
