import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerThin
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerAdjacent

/-! # Exact traces at a first-power cut

A single preassigned table serves both kinds of windows. At a limit
point use the support inside its own hull, including when the cut ordinal
is the height of the level and hence cannot be a parameter.
两类窗口共用预先选定的表。截点恰为层高时也不要求截点作为参数出现。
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

variable {ν' η θ σ γ α τ ρ : M.Domain}
variable (site : PowerSite k w χ β s i A X)
include C site

theoremₛ PowerSite.exact (board : PowerBoard k χ μ s A Q)
    (cover : GradedCover k w X A s β)
    (cf : M.IsCofinality I ν β) (wn : M.mem w ν) :
    ∃ Y, ShortClub I χ β Y ∧ ListTraces I Q β Y := by
  haveₛ⟨G,F,fg,ff,down,hit,miss,kind⟩ := site.grades C cover cf wn
  haveₛ⟨p,t,Y,px,anchor,ot,tc,short,read⟩ := site.window C fg ff down cf wn hit miss
  refine ⟨Y,short,?_⟩
  intro ξ xb acc O xo
  haveₛ⟨l,lt,U,win,seg⟩ := (read ξ).mp (short.1.1.2 ξ xb acc)
  have cl := win.closed
  have ol := ot.mem lt
  have lc := tc _ lt
  have data := site.data C fg ff px (site.limit.1.transitive l lc)
  have ox := site.regular.1.1.mem xb
  obtainₛ R,cut := ⟪x ∈ Y | x ∈ ξ⟫
  have window : WindowRow (M := M) X G F s χ p β l ξ := ⟨U,win,seg⟩
  have trace := window.trace Z ot lt read cut
  haveₛ⟨_,hi,lo⟩ := win
  have cx := (seg _).mpr ⟨site.cb,lo.1 _ site.succ.predecessor_mem⟩
  have row := (board.2 _ _ xo).2 cx
  obtain ⟨iu,au,bu⟩ := anchor U cl.2.1 (lo.2.2.1 _ hi.2.1)
  have sub := down U cl lo.1 i site.ib iu
  refine ⟨R,?_,cut⟩
  rcases kind with ⟨_,pair⟩ | ⟨_,_,_,_,pair⟩
  · exact site.thin C pair ⟨_,hi,lo⟩ sub bu ox cx seg ol lc row data trace
  exact site.adjacent C pair ⟨_,hi,lo⟩ sub au bu ox cx seg ol lc row data trace

omit site in
theoremₛ power_exact (hw : M.IsOmega w) (wc : M.mem w χ)
    (cc : M.IsCardinal I χ) (next : M.IsHartogsNumber I μ χ)
    (im : M.mem i μ) (rel : M.IsSetRelationOn I A i)
    (lev : Ja_value_d A μ Y) (num : Ra_local_size_d χ μ Y) :
    ∃ Γ Q, ExactOn I w χ μ Γ Q := by
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  have cm := (next.2 χ cc.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wm := next.1.transitive χ cm w wc
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have lc := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  haveₛ⟨s,os,succ⟩ := KP.ordinal_successor_l k cc.1
  haveₛ⟨Q,board⟩ := power_board C hw inf next lev num s
  haveₛ⟨D,club,read⟩ := ja_first_power_club_l Z hw wm reg lev cm
  haveₛ⟨E,ce,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal im
  haveₛ⟨Γ,cg,both⟩ := oc_inter_club_l I Z hw wm reg club ce
  refine ⟨Γ,Q,cg,board.1,fun x P h => (board.2 x P h).1,?_⟩
  intro β bg ν cf wn
  obtain ⟨bd,be⟩ := (both β).mp bg
  have ib := ((tail β).mp be).2
  haveₛ⟨cb,lim,V,lv,ht,small,a,X,T,_,cut⟩ := read β bd (num _ (cg.1.1 β bg))
  have inc := ja_value_mono_l K₀ cut.above lv cut.level
  have localNum : Ra_local_size_d χ β X := by
    intro x xb
    haveₛ⟨f,fv,ij⟩ := small _ xb
    exact ⟨f,inc _ fv,ij⟩
  have hit := power_cover C hw wc lim cb ib rel succ cut localNum
  have site : PowerSite k w χ β s i A X :=
    ⟨hw,wc,lc,cb,succ,os,ib,rel,⟨a,cut.ordinal,cut.level⟩,
      fun x h => inc _ (((ht x).mp h).1),localNum,
      power_regular Z hw lc lim lv ht cb small cut.toRa_power_cut_d⟩
  exact site.exact C board hit cf wn

end InfinitaryCombinatorics.DoddJensen.Guessing
