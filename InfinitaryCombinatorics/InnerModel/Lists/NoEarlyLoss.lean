import InfinitaryCombinatorics.InnerModel.Lists.ImageNumbers

/-! # No early singularising graph

A parameter giving an unbounded partial function makes a single
small hull reach the cut. Hence no proper segment containing all
smaller charts can have such a parameter.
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

variable {w χ μ β r F J R H W V a Y c s d q : M.Domain}

theoremₛ ContainsRows.high_root (all : ContainsRows (M := M) χ μ J R β W)
    (hw : M.IsOmega w) (rows : RegionCharts k χ μ H J R)
    (it : Dj_iterable_d k μ W V) (sub : M.MemberSubset V W)
    (lim : M.IsLimitOrdinal β) (cb : M.mem χ β) (bm : M.mem β μ)
    (qw : M.mem q W) (bad : PartialLoss (M := M) β q) :
    ∃ e X U ρ p j, Dj_mouse1_d k w e X U ∧ ¬ M.mem e β ∧
      M.SuccessorOf ρ χ ∧ Dj_gen1_d k w e X U ρ p ∧
      Spred_s1_emb_d I X U W V j ∧ Rd_entry_d e μ j := by
  haveₛ⟨one,i,ib,un⟩ := bad
  haveₛ⟨b,bb,hb,hi⟩ := common_above C lim cb ib
  have st := it.stage_l Z
  have cm := st.ordinal.transitive _ bm _ cb
  haveₛ⟨a,oa,lw⟩ := st.level
  have tw := ja_value_trans_l K₀ lw
  have bw := tw _ st.index _ (st.ordinal.transitive _ bm _ bb)
  haveₛ⟨x,pair⟩ := I.total b q
  have xw := (ja_value_closed_l K₀ oa lw).1 .opair b q b bw qw bw x (rd_opair_value_l Z.1 pair)
  haveₛ⟨e,X,U,j,c,A,P,t,S,m,_,⟨ρ,p,suc,gen⟩,sw,sx,u,⟨v,vx⟩,fix⟩ :=
    it.name_core_l Z hw cm xw
  have same : Ra_cut_d V W V := ⟨fun z h => ⟨sub z h,h⟩,fun _ _ h => h⟩
  obtain rfl := ra_cut_unique_l Z.1 sw.1 same
  have st' := m.2.1.stage_l Z
  haveₛ⟨_,_,lx⟩ := st'.level
  have tx := ja_value_trans_l K₀ lx
  have emb : Spred_s1_emb_d I X U W A j := ⟨t,S,c,P,sx.2,sw.2,u⟩
  have em := index_image Z st' st sw.1 emb
  haveₛ⟨B,g,Bb,gq,_⟩ := (u.s0_l I).kpair_preimage_l k sx.2 sw.2 tx tw vx pair
  have out := all.reaches Z rows emb tx tw (fun z zc => fix z (.inl zc))
    (fix χ (.inr rfl)) em gq lim.1 cb bm st.ordinal bb hb Bb
    (fun x y z f g => Z.1.eq_of_same_members _ _ (one x y z f g)) hi un
  exact ⟨e,X,U,ρ,p,j,m,out,suc,gen,emb,em⟩

theoremₛ FirstReaching.regular_below (first : FirstReaching k w μ r F β s d a Y)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
    {ρ : M.Domain} (succ : M.SuccessorOf ρ χ) (rr : M.mem ρ r) (rm : M.mem r μ)
    (rows : RegionCharts k χ μ H J R)
    (lim : M.IsLimitOrdinal β) (cb : M.mem χ β) (bm : M.mem β μ)
    (ca : M.mem c a) (cw : Ja_value_d F c W) (all : ContainsRows (M := M) χ μ J R β W) :
    RegularCut (M := M) W β := by
  apply regular_of_no_loss lim
  intro q qw bad
  haveₛ⟨b,bb,hb⟩ := lim.2.2 χ cb
  have mw := (all b bb hb).1
  have cmp := first.2.2.1
  have oa := (cmp.1.level_l Z).1
  have stage := comparison_stage C hw inf next club
  haveₛ⟨V,cut,it⟩ := cmp.initial C hw stage (oa.mem ca) cw (oa.transitive _ ca) mw
  haveₛ⟨e,X,U,v,p,j,m,out,suc,gen,emb,em⟩ :=
    all.high_root C hw rows it (fun z h => (cut.1 z h).1) lim cb bm qw bad
  obtain rfl := succ.eq Z.1 suc
  haveₛ⟨t,tag⟩ := pc_triple_exists_l k e X U
  have short : Dj_short_d k w r t := ⟨e,X,U,χ,_,p,tag,m,rr,succ,gen⟩
  haveₛ⟨u,L,h⟩ := compare_short C hw inf next club rm short tag
  have uc := h.bound_of_embedding C hw stage tag it (oa.mem ca) cw cut emb em
  have ua := KP.ordinal_mem_transitive_of_subset_l k (h.1.level_l Z).1 (oa.mem ca) uc oa.transitive ca
  exact out (first.below Z lim.1 short h ua)

end InfinitaryCombinatorics.DoddJensen.Guessing
