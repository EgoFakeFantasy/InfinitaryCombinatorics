import InfinitaryCombinatorics.InnerModel.Lists.PredicateLevels
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallRelation
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Bounded predicates and ordinal bounds for short clubs

Use the full predicate class to test cardinality. A code of a small
injection that occurs arbitrarily late can be read at the ambient
successor. The uniform order bound may be a collapsed ordinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


theoremₛ predicate_levels : PredicateLevelsLaw k := by
  intro w χ μ hw wc cc next i im A Y rel lev ρ rm
  have ic : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive w wc)⟩
  have cm := (next.2 χ cc.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wm := next.1.transitive χ cm w wc
  have reg := ZFC.hartogs_regular_l I C hw ic next
  constructor
  · intro b bm
    constructor
    · rintro ⟨f,h,inj⟩
      have by' := ja_value_ordinals_l K next.1 lev b bm
      have ry := ja_value_ordinals_l K next.1 lev ρ rm
      obtain_dep ⟨P,py,prod⟩ := ja_prod_l k (ja_value_closed_l K next.1 lev).1 by' ry
      refine ⟨f,h.bounded_subset_l Z hw wm reg.isCardinal lev im rel py ?_,inj⟩
      intro z zf
      obtain_dep ⟨a,ab,c,cr,t⟩ := (fn0_of_function_l k inj.1).1 z zf
      exact (prod z).mpr ⟨a,ab,c,cr,t⟩
    rintro ⟨f,fy,inj⟩
    exact ⟨f,⟨μ,Y,next.1,lev,fy⟩,inj⟩
  intro cr size
  constructor
  · intro b bm X lx
    obtain_dep ⟨_,num⟩ := ja_cardinal_bound_l Z hw ic (next.1.mem bm) lx
      ((next.2 b (next.1.mem bm)).mp bm)
    obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I cr
    exact ZF.exists_compositionInjection Z I num inc
  obtain_dep ⟨Γ,club,hit⟩ := ja_relation_approach_l Z hw wm reg lev rm im rel
  refine ⟨Γ,club,?_⟩
  intro γ gg
  obtain_dep ⟨f,fy,inj⟩ := size γ (club.1.1 γ gg)
  obtain_dep ⟨U,B,lu,cl,short,cuts⟩ := (hit γ gg).2 ⟨f,fy,(co_inj0_iff_l k).mpr inj⟩
  exact ⟨U,B,lu,⟨cl,short⟩,cuts⟩

theoremₛ predicateLevels_derives : Derives ZFC predicateLevels := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  exact (predicateLevels_iff (ZFC.models_zf_l h)).mpr (predicate_levels h)

theoremₛ bounded_levels : BoundedLevelLaw k :=
  (predicate_levels C).at_cardinal Z

theoremₛ boundedLevels_derives : Derives ZFC boundedLevels := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  exact (boundedLevels_iff (ZFC.models_zf_l h)).mpr (bounded_levels h)

end InfinitaryCombinatorics.DoddJensen.Guessing
