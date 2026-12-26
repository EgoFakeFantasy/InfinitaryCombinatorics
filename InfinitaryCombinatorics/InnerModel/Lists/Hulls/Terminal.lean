import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ProgramSubsets

/-! # Excluding the terminal successor

An ordinary first grade cannot cover, so the measured programs preserve
regularity at the cut and add no bounded subset. Apply the short-mouse
construction at the successor itself.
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

theoremₛ TerminalAt.impossible (hw : M.IsOmega w) (wc : M.mem w χ)
    (cc : M.IsCardinal I χ) (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (cf : M.IsCofinality I ν β) (bm : M.mem β μ)
    (succ : M.SuccessorOf s χ) (sr : M.mem s r) (rm : M.mem r μ)
    (fil : Oc_club_filter_d μ P) (rows : RegionCharts k χ μ H J R)
    (board : TraceBoard I χ μ P s A Q) (atβ : TerminalAt k w χ μ r P J R A β)
    (no : NoTrace k χ Q β) : False := by
  haveₛ⟨cb,rb,lim,mul,missing,z,d,a,Y,c,X,V,first,lo,last,mx,cut,it,early,sc,step⟩ := atβ
  haveₛ⟨_,oc,lx,reg,contains,_⟩ := last
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  have lc := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  have stage := comparison_stage C hw inf next fil
  have mo := stage.2.1.isCardinal.1
  have sb := lim.1.transitive _ rb
  have os := (mo.mem rm).mem sr
  have sm := (mo.mem rm).transitive _ sr
  have site : WindowSite k w χ μ β s P X :=
    ⟨hw,wc,cb,bm,stage.2.1,fil,os,succ.predecessor_mem,
      fun _ h => mo.transitive _ rm _ (sm _ h),reg,H,J,R,rows,contains⟩
  haveₛ⟨X₀,U₀,W,_,ux,iter⟩ := first.2.2.1.2.2
  have env : ProgramCase k w χ μ β s P X Y :=
    ⟨site,mx,succ,fun _ h => sb _ (sm _ h),⟨ν,cf,omega_one_gt C hw one⟩,
      ⟨d,X₀,U₀,W,ux,iter,first.2.1⟩,A,Q,board,fun H h t => no H h (t.late lim.1)⟩
  have tx := ja_value_trans_l K₀ lx
  haveₛ⟨O,⟨dst⟩⟩ := ra_measured_l Z hw (tx _ mx _ stage.1) mo (tx _ mx)
    (fil.meet_l I Z hw stage.1 stage.2.1) oc lx step
  obtain rfl := ra_cut_unique_l Z.1 cut dst.cut
  have miss : ¬ PlainFill (M := M) X dst.G s β := by
    intro fill
    exact resistance_law C w χ μ ν r P β s X dst.V z d a Y c Q hw wc cc next one cf cb bm
      succ sr rm fil first lx mx dst.cut it reg site.charts sc step ⟨A,board⟩ no
      ⟨dst.γ,dst.L,dst.z,dst.rank,dst.order,dst.G,dst.H,dst.base,fill⟩
  haveₛ⟨D,ed,short⟩ := first.short C hw lc cb rb mul rows lo
    (env.regular C dst miss) (env.early C dst miss early)
  exact missing D ed short

end InfinitaryCombinatorics.DoddJensen.Guessing
