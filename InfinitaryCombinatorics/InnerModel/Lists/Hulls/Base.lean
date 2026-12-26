import InfinitaryCombinatorics.InnerModel.Lists.Hulls.FirstGrade

/-! # The zero grade cannot cover at a first reaching height

A parameter of the predecessor belongs to a short mouse image. The
canonical successful-witness operation commutes with that image. A
cover would fix every ordinal below the target cut and force the short
mouse to reach at a strictly smaller height.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}
variable {L n m J R' Q A' H₀ : M.Domain}

theoremₛ flag_image (hw : M.IsOmega w) (src : Ra_level_d B N)
    (ord : Ra_ordered_d A X L) (flag : Ra_sw_flag_d k A X L G)
    (emb : Spred_s1_emb_d I N B X A j)
    (ran : ∀ y, M.mem y D ↔ ∃ x, Rd_entry_d x y j) : Ra_tclosed_d X G D := by
  haveₛ⟨a,oa,ln⟩ := src
  haveₛ⟨b,ob,lx⟩ := ord.level
  haveₛ⟨g,og,ox⟩ := ord.order
  haveₛ⟨h,R,oh,on'⟩ := ja_order_rep_l Z oa ln
  haveₛ⟨_,_,_,_,sn,sx,f⟩ := emb
  haveₛ⟨e,empty,ew⟩ := hw.1.1
  obtainₛ E,space := ⟪w ⟶ N⟫ using I
  haveₛ⟨F,_,grade,_⟩ := ra_grade_exists_l Z hw oa ln oh on' sn space e ew
  have comm := f.sw_flag_l Z oa ln ob lx oh on' og ox sn sx (grade.zero_l empty) flag
  have act := f.s0_l I
  have fn := grade.functions_l.1
  have cl := ra_tclosed_self_l k (ja_value_closed_l K₀ oa ln).1 fn
  apply cl.image_l Z sn sx act (ja_value_trans_l K₀ ln) (ord.trans_l Z) fn comm
  intro y
  exact (ran y).trans (exists_congr fun _ =>
    (and_iff_right_of_imp fun xy => act.inject.1.input_mem_of_pairMember xy).symm)

theoremₛ WindowSite.flag_root (site : WindowSite k w χ μ β s P X)
    (succ : M.SuccessorOf s χ) (it : Dj_iterable_d k μ X A) (sub : M.MemberSubset A X)
    (ord : Ra_ordered_d A X L) (flag : Ra_sw_flag_d k A X L G)
    (cover : PlainFill (M := M) X G s β) :
    ∃ e N U p j, Dj_mouse1_d k w e N U ∧ ¬ M.mem e β ∧ Dj_gen1_d k w e N U s p ∧
      Spred_s1_emb_d I N U X A j ∧ Rd_entry_d e μ j := by
  haveₛ⟨q,qx,fill⟩ := cover
  have st := it.stage_l Z
  haveₛ⟨e,N,U,j,c,A',R,t,S,m,_,⟨ρ,p,suc,gen⟩,sw,sn,u,⟨v,vq⟩,fix⟩ :=
    it.name_core_l Z site.omega (site.sm _ site.cs) qx
  have same : Ra_cut_d A X A := ⟨fun z h => ⟨sub z h,h⟩,fun _ _ h => h⟩
  obtain rfl := ra_cut_unique_l Z.1 sw.1 same
  obtain rfl := succ.eq Z.1 suc
  have st' := m.2.1.stage_l Z
  have emb : Spred_s1_emb_d I N U X A' j := ⟨t,S,c,R,sn.2,sw.2,u⟩
  have em := index_image Z st' st sw.1 emb
  haveₛ⟨_,_,ln⟩ := st'.level
  have map := emb.bounded_l k (ja_value_trans_l K₀ ln) (ord.trans_l Z)
  obtainₛ D,ran := ⟪ranₛ(j)⟫ via map.inject.1
  have closed := flag_image C site.omega st'.level ord flag emb ran
  have low z (zs : M.mem z s) : Rd_entry_d z z j :=
    fix z (((succ z).mp zs).imp_right fun eq => Z.1.eq_of_same_members _ _ eq)
  have bd := fill D closed (fun z zs => (ran z).mpr ⟨z,low _ zs⟩) ((ran _).mpr ⟨v,vq⟩)
  refine ⟨e,N,U,p,j,m,?_,gen,emb,em⟩
  intro eb
  have ee : Rd_entry_d e e j := by
    rcases site.cut.1.1.compare_eq_l Z.1 site.cb eb with eq | ce | ec
    · exact eq ▸ low _ site.cs
    · haveₛ⟨_,_,_,rows,all⟩ := site.charts
      haveₛ⟨_,ze⟩ := (ran _).mp (bd _ eb)
      exact (all.fixed Z rows emb (ja_value_trans_l K₀ ln) (ord.trans_l Z)
        (fun _ h => fix _ (.inl h)) (low _ site.cs) site.cut.1.1 eb ce ze).1
    exact fix _ (.inl ec)
  have eq := map.inject.1.1.2 e e μ ee em
  exact KP.mem_irrefl_d k μ (eq ▸ site.regular.isCardinal.1.transitive _ site.bm _ eb)

theoremₛ FirstReaching.no_flag (first : FirstReaching k w μ r P β z d a Y)
    (site : WindowSite k w χ μ β s P X) (succ : M.SuccessorOf s χ)
    (sr : M.mem s r) (rm : M.mem r μ) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (ca : M.mem c a) (lx : Ja_value_d P c X)
    (cut : Ra_cut_d P X A) (it : Dj_iterable_d k μ X A)
    (ord : Ra_ordered_d A X L) (flag : Ra_sw_flag_d k A X L G) :
    ¬ PlainFill (M := M) X G s β := by
  intro fill
  haveₛ⟨e,N,U,p,j,m,out,gen,emb,em⟩ :=
    site.flag_root C succ it (fun _ h => (cut.1 _ h).1) ord flag fill
  haveₛ⟨t,tag⟩ := pc_triple_exists_l k e N U
  have short : Dj_short_d k w r t := ⟨e,N,U,χ,s,p,tag,m,sr,succ,gen⟩
  have stage := comparison_stage C site.omega inf next site.filter
  have oa := (first.2.2.1.1.level_l Z).1
  haveₛ⟨u,_,h⟩ := compare_short C site.omega inf next site.filter rm short tag
  have uc := h.bound_of_embedding C site.omega stage tag it (oa.mem ca) lx cut emb em
  have ua := KP.ordinal_mem_transitive_of_subset_l k (h.1.level_l Z).1 (oa.mem ca) uc oa.transitive ca
  exact out (first.below Z site.cut.1.1 short h ua)

end InfinitaryCombinatorics.DoddJensen.Guessing
