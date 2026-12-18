import InfinitaryCombinatorics.Forcing.Boolean.LocalAdditivity
import CategoryHitReduction

/-! Cofinality of the meager ideal is below localization domination. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

open BaireCategory InternalRelation YesMetaZFC.SetTheory.Combinatorics
variable {S N d h l : M.Domain}

theoremₛ diff_to_local (width : M.IsSetFunctionFromTo pairs h w w) :
    (diffSystem pairs w).dual.Reduces (locSystem pairs w h) pairs := by
  obtain_dep ⟨_,src⟩ := slalom_space Z (w := w) h
  exact hit_reduction Z hw (different_iff Z hw) (fun _ _ => caught_iff Z) width src
    (fun _ sl => ((slot_iff Z).mp sl).2)

theoremₛ hitting_iff {Q} :
    (diffSystem pairs w).dual.Covers Q ↔ Hitting_d pairs w Q := by
  constructor
  · rintro ⟨sub,all⟩
    refine ⟨sub,fun d fd => ?_⟩
    obtain_dep ⟨q,hq,ok⟩ := all d fd
    exact ⟨q,hq,Classical.byContradiction fun no => ok ((different_iff Z hw q d).mpr no)⟩
  rintro ⟨sub,all⟩
  refine ⟨sub,fun d fd => ?_⟩
  obtain_dep ⟨q,hq,hit⟩ := all d fd
  exact ⟨q,hq,fun no => (different_iff Z hw q d).mp no hit⟩

/-- A dominating family and a family that hits all functions give
a basis for the ideal. Each input family has size at most k. -/
theoremₛ cof_of_hits (space : Space_d pairs w S N) (cof : Cof_d pairs w S N l)
    (dn : DomLeast_d pairs w d) (card : M.IsCardinal pairs k)
    (dk : d = k ∨ M.mem d k) (up : (diffSystem pairs w).dual.Upper pairs k) :
    l = k ∨ M.mem l k := by
  have sub : M.MemberSubset d k := dk.elim (fun e => e ▸ fun _ h => h)
    card.1.transitive.memberSubset
  have wd := ev_d_gt_omega_l pairs zf hw space.2 dn.1
    ((Characteristics.d_number Z hw space.2 d).mp dn).2
  have inf : M.IsInfiniteCardinal pairs w k := ⟨card,ZF.exists_inclusionInjection zf pairs
    (card.1.transitive.memberSubset (sub w wd))⟩
  obtain_dep ⟨D,⟨i,hi⟩,dom⟩ := dn.2.1
  obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨Q,size,hit⟩ := up
  have least : (inclusion M w S N).Minimum pairs l := minimum_iff.mpr cof
  exact least.le Z card.1 (cofinal_from_hits Z hw space inf dom ((hitting_iff Z hw).mp hit)
    (ZF.exists_compositionInjection zf pairs hi hj) size)

theoremₛ cof_le_loc (space : Space_d pairs w S N) (cof : Cof_d pairs w S N l)
    (dn : DomLeast_d pairs w d) (width : M.IsSetFunctionFromTo pairs h w w)
    (loc : LocDom_d pairs w h k) :
    (l = k ∨ M.mem l k) ∧ ∀ e, DiffBound_d pairs w e → e = k ∨ M.mem e k := by
  have least : (locSystem pairs w h).Minimum pairs k := loc
  have dk := least.ge Z dn.1.1 (fun _ lt => loc_lower_dom Z hw (dom_at Z hw dn) h lt)
  have up := (diff_to_local Z hw width).upper Z loc.1.1 least.2.1
  refine ⟨cof_of_hits Z hw space cof dn loc.1 dk up,fun e he => ?_⟩
  have bn : (diffSystem pairs w).dual.Minimum pairs e := he
  exact bn.le Z loc.1.1 up

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
