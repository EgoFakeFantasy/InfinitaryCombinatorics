import InfinitaryCombinatorics.InnerModel.Lists.ShortComparison

/-! # Comparing both original numberings in one terminal level

The two hulls may differ. Their comparisons use the very same club
filter, so the higher of the two levels preserves both original graphs.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable {w χ μ r ρ F X U b f g : M.Domain}

theoremₛ comparison_stage (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F) :
    Dj_compare_stage_d k w μ F :=
  ⟨(next.2 w (hw.isOrdinal k)).mpr inf.2,ZFC.hartogs_regular_l I C hw inf next,club⟩

variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
  (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
  (succ : M.SuccessorOf ρ χ) (rr : M.mem ρ r) (rm : M.mem r μ)
  (it : Dj_iterable_d k μ X U) (cb : M.mem χ b) (bm : M.mem b μ)
include hw inf next club succ rr rm it cb bm

theoremₛ Numbers.compare (num : Numbers I χ b f) (fx : M.mem f X) :
    ∃ s d a Y, Dj_short_d k w r s ∧ M.mem b d ∧ Compared k w μ F s d a Y ∧ M.mem f Y := by
  obtain_dep ⟨d,L,V,u,p,m,bd,fl,step,gen⟩ := num.mouse Z hw it cb bm fx
  obtain rfl := succ.eq Z.1 step
  obtain_dep ⟨s,tag⟩ := pc_triple_exists_l k d L V
  have short : Dj_short_d k w r s := ⟨d,L,V,χ,_,p,tag,m,rr,succ,gen⟩
  obtain_dep ⟨a,Y,h⟩ := compare_short C hw inf next club rm short tag
  exact ⟨s,d,a,Y,short,bd,h,h.carries Z tag bd cb num fl⟩

theoremₛ simultaneous_numberings (fx : M.mem f X) (nf : Numbers I χ b f)
    (gx : M.mem g X) (ng : Numbers I χ b g) :
    ∃ s d a Y, Dj_short_d k w r s ∧ M.mem b d ∧ Compared k w μ F s d a Y ∧
      M.mem f Y ∧ M.mem g Y := by
  obtain_dep ⟨s,d,a,Y,ss,bd,h,fy⟩ := nf.compare C hw inf next club succ rr rm it cb bm fx
  obtain_dep ⟨t,e,u,T,ts,be,v,gt⟩ := ng.compare C hw inf next club succ rr rm it cb bm gx
  have oa := (h.1.level_l Z).1
  have ou := (v.1.level_l Z).1
  rcases KP.ordinal_trichotomy_l k oa ou with eq | lt | gt'
  · have sub : M.MemberSubset a u := by rw [eq]; exact fun _ x => x
    exact ⟨t,e,u,T,ts,be,v,ja_value_mono_l K₀ sub h.2.1 v.2.1 f fy,gt⟩
  · exact ⟨t,e,u,T,ts,be,v,ja_value_mono_l K₀ (ou.transitive a lt) h.2.1 v.2.1 f fy,gt⟩
  · exact ⟨s,d,a,Y,ss,bd,h,fy,ja_value_mono_l K₀ (oa.transitive u gt') v.2.1 h.2.1 g gt⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
