import InfinitaryCombinatorics.InnerModel.Lists.FirstLoss
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseNoDrop

/-! # Comparison height of a hull in a true initial segment

Use no-drop only in its height component. The index in the target
is the actual regular cardinal and the trace is computed there.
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

variable {w χ μ r F s d a Y c W V f X U j x b : M.Domain}

theoremₛ Compared.initial (h : Compared k w μ F s d a Y)
    (hw : M.IsOmega w) (stage : Dj_compare_stage_d k w μ F)
    (oc : M.IsOrdinal c) (cw : Ja_value_d F c W) (ca : M.MemberSubset c a)
    (mw : M.mem μ W) : ∃ V, Ra_cut_d F W V ∧ Dj_iterable_d k μ W V := by
  obtain_dep ⟨_,_,_,code,_,run⟩ := h.2.2
  obtain_dep ⟨_,_,_,⟨_,_,_,tag,m,_⟩,_⟩ := h.1
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag code
  have it := run.iterable_l Z m.2.1
  obtain ⟨_,seq⟩ := stage.2.1.hasCofinalSequence
  have top := (run.club_level_l Z hw stage.1 stage.2.1 seq.isLimitOrdinal stage.2.2).1
  obtain_dep ⟨V,cut⟩ := ra_cut_exists_l k F W
  exact ⟨V,cut,it.initial_l Z (dj_initial_of_cut_l Z oc (h.1.level_l Z).1 ca cw h.2.1 cut top) mw⟩

theoremₛ Compared.bound_of_embedding (h : Compared k w μ F s d a Y)
    (hw : M.IsOmega w) (stage : Dj_compare_stage_d k w μ F)
    (tag : Rd_triple_d s d X U) (it : Dj_iterable_d k μ W V)
    (oc : M.IsOrdinal c) (cw : Ja_value_d F c W) (cut : Ra_cut_d F W V)
    (emb : Spred_s1_emb_d I X U W V j) (dt : Rd_entry_d d μ j) :
    M.MemberSubset a c := by
  obtain_dep ⟨_,_,_,⟨_,_,_,code,m,_,_,_,_,tuple,key⟩,ax⟩ := h.1
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l code tag
  obtain ⟨rfl,_,_⟩ := rd_triple_injective_l ax tuple
  have card := stage.2.1.isCardinal
  have inf : M.IsInfiniteCardinal I w μ :=
    ⟨card,ZF.exists_inclusionInjection Z I (card.1.transitive w stage.1)⟩
  obtain_dep ⟨ν,hn⟩ := ZF.exists_hartogsNumber Z I μ
  have tn := (hn.2 μ card.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have reg := ZFC.hartogs_regular_l I C hw inf hn
  rcases KP.ordinal_trichotomy_l k key.1 oc with eq | lt | gt
  · rw [eq]; exact fun _ h => h
  · exact oc.transitive _ lt
  · exact (key.no_initial_l Z tn reg m it (fun i hi => (cut.1 i hi).1) emb dt oc cw cut gt).elim

/-- A parameter already in the proper segment can be read in a short
mouse of height at most that of the segment. -/
theoremₛ Numbers.bounded_mouse (num : Numbers I χ b f) (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w χ) (next : M.IsHartogsNumber I μ χ)
    (club : Oc_club_filter_d μ F) {ρ : M.Domain} (succ : M.SuccessorOf ρ χ)
    (rr : M.mem ρ r) (rm : M.mem r μ) (it : Dj_iterable_d k μ W V)
    (oc : M.IsOrdinal c) (cw : Ja_value_d F c W) (cut : Ra_cut_d F W V)
    (cb : M.mem χ b) (bm : M.mem b μ) (fw : M.mem f W)
    (xw : M.mem x W) (xb : M.MemberSubset x b) :
    ∃ t e u L X U, Dj_short_d k w r t ∧ M.mem b e ∧ Compared k w μ F t e u L ∧
      M.MemberSubset u c ∧ Rd_triple_d t e X U ∧ M.mem x X := by
  obtain_dep ⟨e,X,U,v,p,A,j,m,be,_,xx,suc,gen,av,emb,dt⟩ := num.mouse_with Z hw it cb bm fw xw xb
  have same : Ra_cut_d V W V := ⟨fun i hi => ⟨(cut.1 i hi).1,hi⟩,fun _ _ h => h⟩
  obtain rfl := ra_cut_unique_l Z.1 av same
  obtain rfl := succ.eq Z.1 suc
  obtain_dep ⟨t,tag⟩ := pc_triple_exists_l k e X U
  have short : Dj_short_d k w r t := ⟨e,X,U,χ,_,p,tag,m,rr,succ,gen⟩
  obtain_dep ⟨u,L,h⟩ := compare_short C hw inf next club rm short tag
  exact ⟨t,e,u,L,X,U,short,be,h,
    h.bound_of_embedding C hw (comparison_stage C hw inf next club) tag it oc cw cut emb dt,tag,xx⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
