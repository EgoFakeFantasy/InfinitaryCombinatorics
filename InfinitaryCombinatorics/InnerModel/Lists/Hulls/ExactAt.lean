import InfinitaryCombinatorics.InnerModel.Lists.Hulls.RootGeneration
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ProgramRegular

/-! # The catalogue supplies actual traces on their own rows

At a regular cut of the terminal iterate use the weak graph below grade zero.
At a last successor, failure of exact registration gives the same regular cut
by the finite measured programs.
末层正则时用第零级以下的弱图。如果最后一步是后继，逐点登记失败会迫使终层同样正则。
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

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable (hw : M.IsOmega w) (wc : M.mem w χ)
  (inf : M.IsInfiniteCardinal I w χ) (next : M.IsHartogsNumber I μ χ)
  (fil : Oc_club_filter_d μ P) (succ : M.SuccessorOf s χ)
  (sr : M.mem s r) (rm : M.mem r μ) (rb : M.mem r β)
  (rows : RegionCharts k χ μ H J R)
  (cb : M.mem χ β) (bm : M.mem β μ)
  (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
  (board : TraceBoard I χ μ P s A Q)
include C hw wc inf next fil succ sr rm rb rows cb bm cf wn board

theoremₛ FirstReaching.exact (first : FirstReaching k w μ r P β z d a Y)
    (lo : LowerRows (M := M) χ μ J R P β a) (cut : RegularCut (M := M) Y β) :
    ∃ D, ShortClub I χ β D ∧ ListTraces I Q β D := by
  have cmp := first.2.2.1
  have oa := (cmp.1.level_l Z).1
  have stage := comparison_stage C hw inf next fil
  have reg := stage.2.1
  have mo := reg.isCardinal.1
  have sb : M.MemberSubset s β := fun _ h =>
    (mo.mem bm).transitive r rb _ ((mo.mem rm).transitive s sr _ h)
  have contains : ContainsRows (M := M) χ μ J R β Y := by
    intro x xb cx
    haveₛ⟨u,ua,L,ll,ml,_,⟨f,fl,xf⟩,g,gl,xg⟩ := lo x xb cx
    have sub := ja_value_mono_l K₀ (oa.transitive u ua) ll cmp.2.1
    exact ⟨sub _ ml,⟨f,sub _ fl,xf⟩,g,sub _ gl,xg⟩
  have site : WindowSite k w χ μ β s P Y :=
    ⟨hw,wc,cb,bm,reg,fil,(mo.mem rm).mem sr,succ.predecessor_mem,
      fun _ h => mo.transitive _ bm _ (sb _ h),cut,H,J,R,rows,contains⟩
  haveₛ⟨_,X,U,_,ρ,p,tag,mouse,rr,_,gen⟩ := first.1
  haveₛ⟨_,_,V,code,ux,run⟩ := cmp.2.2
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag code
  obtain ⟨trace,lev⟩ := run.club_level_l Z hw stage.1 reg reg.isLimitOrdinal fil
  have my := run.stage_l.index
  refine site.thin_short C lev my trace inf succ sb cf wn board ux run first.2.1 ?_
  intro L F ord flag
  exact generated_image C hw mouse gen run first.2.1 cut.1.1
    (cut.1.1.transitive r rb _ rr) (site.local_numbers C lev my) succ ord flag

omit cb in
theoremₛ CatalogueAt.exact (data : CatalogueAt k w χ μ r P J R A β) :
    ∃ D, ShortClub I χ β D ∧ ListTraces I Q β D := by
  haveₛ⟨cb,lim,z,d,a,Y,c,X,V,first,lo,last,mx,cut,it,_⟩ := data
  have finish := first.exact C hw wc inf next fil succ sr rm rb rows cb bm cf wn board lo
  have alt := last.alternatives C hw inf next fil succ sr rm rows lim cb bm first
  haveₛ⟨_,oc,lx,reg,contains,_⟩ := last
  rcases alt with eq | ⟨sc,step⟩
  · exact finish (eq ▸ reg)
  apply Classical.byContradiction
  intro missing
  have stage := comparison_stage C hw inf next fil
  have mo := stage.2.1.isCardinal.1
  have sb : M.MemberSubset s β := fun _ h =>
    lim.1.transitive r rb _ ((mo.mem rm).transitive s sr _ h)
  have site : WindowSite k w χ μ β s P X :=
    ⟨hw,wc,cb,bm,stage.2.1,fil,(mo.mem rm).mem sr,succ.predecessor_mem,
      fun _ h => mo.transitive _ bm _ (sb _ h),reg,H,J,R,rows,contains⟩
  haveₛ⟨X₀,U₀,W,_,ux,iter⟩ := first.2.2.1.2.2
  have env : ProgramCase k w χ μ β s P X Y :=
    ⟨site,mx,succ,sb,⟨ν,cf,wn⟩,⟨d,X₀,U₀,W,ux,iter,first.2.1⟩,
      A,Q,board,fun D short traces => missing ⟨D,short,traces⟩⟩
  have tx := ja_value_trans_l K₀ lx
  haveₛ⟨O,⟨dst⟩⟩ := ra_measured_l Z hw (tx _ mx _ stage.1) mo (tx _ mx)
    (fil.meet_l I Z hw stage.1 stage.2.1) oc lx step
  obtain rfl := ra_cut_unique_l Z.1 cut dst.cut
  have ord : Ra_ordered_d dst.V X dst.L :=
    ⟨⟨dst.a,dst.old,dst.layer⟩,dst.γ,dst.rank,dst.order⟩
  have miss := first.no_flag C site succ sr rm inf next sc.predecessor_mem lx dst.cut it
    ord (dst.base.zero_l dst.zero)
  exact missing (finish (env.regular C dst miss))

end InfinitaryCombinatorics.DoddJensen.Guessing
