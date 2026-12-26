import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinControl
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinRegister
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.FirstGrade
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability

/-! # A short club with exact traces at the first flag

Here the weak graph is below the first Skolem flag and the iterate itself
is the carrier. Every accumulation cut is registered immediately.
在迭代层自身作第零级比较，短 club 的截面在相应积点本行登记。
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

variable {X₀ U₀ : M.Domain}

variable (site : WindowSite k w χ μ β s P X)
include C site

theoremₛ WindowSite.local_numbers (lev : Ra_level_d P X) (mx : M.mem μ X) :
    Ra_local_size_d χ β X := by
  haveₛ⟨a,oa,lx⟩ := lev
  have tx := ja_value_trans_l K₀ lx
  have bx := tx _ (tx _ mx _ site.bm)
  have cx := bx χ site.cb
  haveₛ⟨_,f,fx,inj⟩ := ra_small_self_l Z oa lx cx
  intro x xb
  rcases site.cut.1.1.compare_eq_l Z.1 site.cb xb with eq | lt | gt
  · subst x
    exact ⟨f,fx,(co_inj0_iff_l k).mpr inj⟩
  · haveₛ⟨_,_,_,rows,all⟩ := site.charts
    haveₛ⟨_,⟨g,gx,xg⟩,_⟩ := all x xb lt
    exact ⟨g,gx,(co_inj0_iff_l k).mpr (rows.2.2.1 _ _ xg)⟩
  haveₛ⟨g,gx,ig⟩ := ja_restrict_injection_l Z oa lx fx (bx _ xb) cx inj
    ((site.cut.1.1.mem site.cb).transitive x gt)
  exact ⟨g,gx,(co_inj0_iff_l k).mpr ig⟩

theoremₛ WindowSite.thin_short (lev : Ra_level_d P X) (mx : M.mem μ X) (cut : Ra_cut_d P X V)
    (inf : M.IsInfiniteCardinal I w χ) (succ : M.SuccessorOf s χ) (sb : M.MemberSubset s β)
    (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
    (board : TraceBoard I χ μ P s A Q)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ X V) (bd : M.MemberSubset β d)
    (hit : ∀ L F, Ra_ordered_d V X L → Ra_sw_flag_d k V X L F → PlainFill (M := M) X F s β) :
    ∃ Y, ShortClub I χ β Y ∧ ListTraces I Q β Y := by
  have hw := site.omega
  have tx : M.TransitiveSet X := by
    haveₛ⟨_,_,lx⟩ := lev
    exact ja_value_trans_l K₀ lx
  have bx := tx _ (tx _ mx _ site.bm)
  have num := site.local_numbers C lev mx
  haveₛ⟨T,step⟩ := ja_step_exists_l K₀ P X
  haveₛ⟨L,G,F,pair,gt,ft⟩ := thin_pair Z hw lev cut step site.cut.1.1 bx site.cb num
  haveₛ⟨_,_,_,high⟩ := pair.high
  have cl := (pair.order.closed_l Z).1
  have frame : WindowFrame k s μ β X T G F :=
    ⟨mx,pair.order.trans_l Z,cl,fn0_function_l k pair.weak.function,high.functions_l.1,
      gt,ft,fun _ c su _ => pair.weak.down C c (fun _ h =>
        su _ (site.ordinal.transitive _ site.cs _ h))⟩
  have start : UniformFill (M := M) X G F s μ β χ :=
    (hit L F pair.order (pair.flag (Z := Z))).upper C cl (bx _ site.cb) succ
  obtain ⟨run⟩ := it.run_l Z
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  have small i (empty : ∀ z, ¬ M.mem z i) (full : UniformFill (M := M) X G F s μ β i) : False := by
    apply pair.weak.not_fill C hw cf wn pair.order lim site.cb bx site.cut num succ
    refine frame.zero_with C site cf wn ?_ empty full
    intro p data
    haveₛ⟨δ,dm,control⟩ := pair.control C site run inf sb ux bd (fun _ t => (empty _ t).elim) data
    exact controlled_seeds C hw (site.wm C) site.regular run data dm control
  have stable_for p i (ic : M.MemberSubset i χ) (data : WindowData k X G F s μ p i) :
      ∃ D, StableTail (M := M) X G F s p i μ β D := by
    haveₛ⟨δ,dm,control⟩ := pair.control C site run inf sb ux bd ic data
    exact controlled_tail C hw (site.wm C) site.regular run data dm control
  haveₛ⟨_,_,_,Y,anchors,data,stable,oi,ic,short,read⟩ := frame.minimal_with C site stable_for start small
  exact ⟨Y,short,site.thin_traces C pair anchors data stable board oi ic short.1 read⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
