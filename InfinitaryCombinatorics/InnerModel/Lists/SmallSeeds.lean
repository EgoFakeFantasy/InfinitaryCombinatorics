import InfinitaryCombinatorics.InnerModel.Lists.OutsideRows

/-! # A uniform tail outside all the relative models of a small family

Code one transitive set T by pulling its membership relation back to
an ordinal smaller than μ. One predicate then contains every relative
constructible set generated from any element of T. Thus the same
cutoff works for every one of those parameters.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate EscapesSeeds / escapesSeeds_m (χ μ F G) in M using p,I :=
  ⟪∀ T, Formula.satisfies_isTransitive_iff(T) →
    Formula.satisfies_cardinalLessOrEqual_iff(T,χ) → ∃ d ∈ μ, χ ∈ d ∧
    ∀ b ∈ μ, d ⊆ b → ∀ s ∈ T,
      (∀ f, Formula.satisfies_orderedPairMem_iff(b,f,F) → ¬ Dj_mouse_construct_d(s,f)) ∧
      (∀ g, Formula.satisfies_orderedPairMem_iff(b,g,G) → ¬ Dj_mouse_construct_d(s,g))⟫

set_predicate CommonStage / commonStage_m (w μ H) in M using p :=
  ⟪∃ Y U, Dj_core_d(w,Y) ∧ Dj_core_d(w,U) ∧ Dj_iterable_d(μ,Y,U) ∧ H ⊆ Y⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {w χ μ T F G H : M.Domain}

theoremₛ escapes_of_outside (ht : M.IsHartogsNumber I μ χ) (all : AllOutside k χ μ F G) :
    EscapesSeeds k χ μ F G := by
  intro S tr size
  obtain_dep ⟨q,cq,f,bj⟩ := ZFC.cardinal_rep_l I C S
  obtain_dep ⟨_,sc⟩ := size
  have qm := (ht.2 q cq.1).mpr (ZF.exists_compositionInjection Z I bj.1 sc)
  obtain_dep ⟨R,rel,code⟩ := wc_pullback_l Z tr bj
  obtain_dep ⟨d,dm,cd,_,tail⟩ := all q qm R rel
  refine ⟨d,dm,cd,?_⟩
  intro b bm db s ss
  have out := tail b bm db
  exact ⟨fun x h mem => out.1 x h (ja_relation_seed_l Z cq.1 rel code ss mem),
    fun x h mem => out.2 x h (ja_relation_seed_l Z cq.1 rel code ss mem)⟩

theoremₛ common_stage (cm : M.mem χ μ)
    (charts : LocalCharts k w χ μ H F G)
    (all : AllOutside k χ μ F G) : CommonStage k w μ H := by
  rcases charts.2.2.1 with ⟨R,rel,_,lev⟩ | stage
  · obtain_dep ⟨d,dm,_,_,tail⟩ := all χ cm R rel
    obtain_dep ⟨f,fh,df,_⟩ := chart_injection k charts.2.2.2.2.2 dm
    exact ((tail d dm (fun _ h => h)).1 f df
      ⟨μ,H,charts.1.2.2.1,lev,fh⟩).elim
  exact stage

theoremₛ escapes_all (ht : M.IsHartogsNumber I μ χ)
    (charts : LocalCharts k w χ μ H F G) (bound : BoundedLimits k μ) :
    CommonStage k w μ H ∧ AllOutside k χ μ F G ∧ EscapesSeeds k χ μ F G := by
  have cm := (ht.2 χ charts.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have all := all_outside Z charts.1.1 ht.1 cm bound charts.2.2.2.2.2
  exact ⟨common_stage C cm charts all,all,escapes_of_outside C ht all⟩

/-- Includes local seeds with an ordinal bound strictly above χ.
Their size in the ambient universe is nevertheless at most χ. -/
theoremₛ no_local_seed (ht : M.IsHartogsNumber I μ χ)
    (charts : LocalCharts k w χ μ H F G) (out : EscapesSeeds k χ μ F G)
    {i : M.Domain} (im : M.mem i μ) (seed : Dj_local_seed_d k w i μ T) : False := by
  obtain_dep ⟨_,_,_,tu⟩ := seed.2.1
  obtain_dep ⟨_,ic⟩ := (ht.2 i (ht.1.mem im)).mp im
  obtain_dep ⟨s,tc,build⟩ := seed.2.2
  obtain_dep ⟨d,dm,_,tail⟩ := out T seed.1 (ZF.exists_compositionInjection Z I tu ic)
  obtain_dep ⟨f,fh,df,_⟩ := chart_injection k charts.2.2.2.2.2 dm
  exact (tail d dm (fun _ h => h) s tc.2.1).1 f df
    (build f ((charts.1.2.2.2.2 f).mp fh))

end InfinitaryCombinatorics.DoddJensen.Guessing
