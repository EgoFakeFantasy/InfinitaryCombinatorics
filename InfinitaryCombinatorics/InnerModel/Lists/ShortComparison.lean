import InfinitaryCombinatorics.InnerModel.Lists.ComparisonHull
import InfinitaryCombinatorics.InnerModel.Lists.NumberingHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHeight

/-! # Simultaneous comparison of short mice at the true successor

Use the comparison height alone for the strict step. The finer
lexicographic order of mouse keys is unnecessary here.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (p : M.Models KP) in
/-- Comparison data of the mouse s at μ with the common predicate F.
The root is d and Y is the actual iterate of height a. -/
set_predicate Compared / compared_m (w μ F s d a Y) in M using p,p.1 :=
  ⟪Dj_mheight_d(w,μ,F,s,a) ∧ Ja_value_d(F,a,Y) ∧
    ∃ X U W, Rd_triple_d(s,d,X,U) ∧ U ⊆ X ∧ Dj_iterate_d(d,X,U,μ,μ,Y,W)⟫

variable {w χ μ r F s t X U d e a b Y T f : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ compared_of_height (height : Dj_mheight_d k w μ F s a)
    (tag : Rd_triple_d s d X U) : ∃ Y, Compared k w μ F s d a Y := by
  have original := height
  obtain_dep ⟨_,_,_,⟨_,_,_,code,m,_,_,_,_,tuple,key⟩,ax⟩ := height
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l code tag
  obtain ⟨rfl,_,_⟩ := rd_triple_injective_l ax tuple
  obtain_dep ⟨_,_,_,_,α,L,Q,G,K,V,_,_,Y,W,c,R,_,suc,rec,_,_,at',_,_,ly⟩ := key
  exact ⟨Y,original,ly,_,_,W,tag,m.2.2.1,α,L,Q,G,K,V,c,R,suc,rec,at'⟩

theoremₛ height_le (left : Dj_mheight_d k w μ F s a)
    (right : Dj_mheight_d k w μ F t b) (sub : M.MemberSubset a b) :
    Dj_height_le_d k w s t := by
  obtain_dep ⟨x,i,p,first,tx⟩ := left
  obtain_dep ⟨y,j,q,last,ty⟩ := right
  exact ⟨μ,F,x,y,a,i,p,b,j,q,first,last,tx,ty,sub⟩

theoremₛ Compared.carries (h : Compared k w μ F s d a Y)
    (tag : Rd_triple_d s d X U) {ζ : M.Domain} (zd : M.mem ζ d)
    (cz : M.mem χ ζ) (num : Numbers I χ ζ f) (fx : M.mem f X) : M.mem f Y := by
  obtain_dep ⟨_,_,_,code,_,run⟩ := h.2.2
  obtain ⟨_,rfl,rfl⟩ := rd_triple_injective_l tag code
  obtain_dep ⟨_,_,_,⟨_,_,_,tag',mouse,_⟩,_⟩ := h.1
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag tag'
  have lim := (mouse.2.1.stage_l Z).limit_l
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z lim.1
  obtainₛ Q, sq := ⟪ζ ×ₖ ζ⟫
  have vz := ZF.v_ordinal_mem_l I Z rank zd
  have vf := v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim vz vz sq)
    (num.graph Z ((lim.1.mem zd).transitive χ cz) sq)
  exact (run.low_rank_l Z (.inr rfl) rank f vf).mp fx

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ compare_short (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
    (rm : M.mem r μ) (short : Dj_short_d k w r s) (tag : Rd_triple_d s d X U) :
    ∃ a Y, Compared k w μ F s d a Y := by
  obtain_dep ⟨_,_,_,_,ρ,_,code,m,rr,_,gen⟩ := short
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag code
  have small := (next.2 ρ ((m.2.1.stage_l Z).ordinal.mem gen.1)).mp (next.1.transitive _ rm _ rr)
  have xc := gen.2.2.2.bound_l C hw inf small
  have wm := (next.2 w (hw.isOrdinal k)).mpr inf.2
  have cm := (next.2 χ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨a,u,p,data⟩ := m.regular_key_l C hw wm (ZFC.hartogs_regular_l I C hw inf next) cm xc club
  obtain_dep ⟨v,tuple⟩ := pc_triple_exists_l k a u p
  have ht : Dj_mheight_d k w μ F s a :=
    ⟨v,u,p,⟨_,_,_,tag,m,⟨χ,cm,xc⟩,a,u,p,tuple,data⟩,tuple⟩
  exact ⟨a,compared_of_height Z ht tag⟩

theoremₛ Compared.cuts (h : Compared k w μ F s d a Y)
    (hw : M.IsOmega w) (stage : Dj_compare_stage_d k w μ F) :
    ∃ D, Oc_club_d μ D ∧ ∀ β, M.mem β D → RegularCut (M := M) Y β := by
  obtain_dep ⟨_,_,_,_,ux,run⟩ := h.2.2
  exact (terminal_law C w μ d _ _ Y _ hw stage.1 stage.2.1 ux run).2.2.1

/-- If a second terminal level contains the numbering, its height
is strictly greater than the height of the first mouse. -/
theoremₛ Compared.strict (h : Compared k w μ F s d a Y)
    (hw : M.IsOmega w) (stage : Dj_compare_stage_d k w μ F) (cd : M.mem χ d)
    {ζ : M.Domain} (dz : M.MemberSubset d ζ) (ob : M.IsOrdinal b)
    (lt : Ja_value_d F b T) (ft : M.mem f T) (num : Numbers I χ ζ f) :
    M.mem a b := by
  obtain_dep ⟨_,_,_,_,ux,run⟩ := h.2.2
  have miss := (terminal_law C w μ d _ _ Y _ hw stage.1 stage.2.1 ux run).2.1
  exact miss.higher Z (h.1.level_l Z).1 h.2.1 χ cd ζ dz b T ob lt f ft num

end InfinitaryCombinatorics.DoddJensen.Guessing
