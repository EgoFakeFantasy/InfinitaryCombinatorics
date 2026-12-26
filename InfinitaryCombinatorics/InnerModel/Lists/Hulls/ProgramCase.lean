import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ProgramCuts

/-! # The first new operation cannot generate the missing initial segment

A single partial comparison of the next operation suffices. If it could
generate all ordinals, the minimal covering input would give a short club
whose every cut was already in the fixed table.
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

/-- The successor configuration at a missed trace. No assumption on the
computations of either level is included. -/
structure ProgramCase (k : M.Models KP) (w χ μ β s P X Y : M.Domain) : Prop where
  site : WindowSite k w χ μ β s P X
  top : M.mem μ X
  succ : M.SuccessorOf s χ
  below : M.MemberSubset s β
  cofinality : ∃ ν, M.IsCofinality (kp_pair_l k) ν β ∧ M.mem w ν
  run : ∃ d X₀ U₀ V, M.MemberSubset U₀ X₀ ∧ Dj_iterate_d k d X₀ U₀ μ μ Y V ∧
    M.MemberSubset β d
  missed : ∃ A Q, TraceBoard (kp_pair_l k) χ μ P s A Q ∧
    ∀ H, ShortClub (kp_pair_l k) χ β H → ¬ ListTraces (kp_pair_l k) Q β H

variable (env : ProgramCase k w χ μ β s P X Y) (dst : Ra_measured_m k w μ P X Y O)
include env dst

theoremₛ ProgramCase.down (g : Stronger (M := M) X R dst.G)
    (cl : Ra_tclosed_d X R U) (su : M.MemberSubset s U)
    (yb : M.mem y β) (yu : M.mem y U) : M.MemberSubset y U :=
  env.site.closed_down C ⟨⟨dst.a,dst.old,dst.layer⟩,dst.γ,dst.rank,dst.order⟩
    (fun _ h => (dst.cut.1 _ h).1) dst.base (g U cl) su yb yu

theoremₛ Guard.frame (good : Guard (M := M) P μ s X Y dst.G β R)
    (fy : M.mem F Y) (fn : Fn0_d X X F) : WindowFrame k s μ β X Y R F :=
  ⟨env.top,(dst.base_l Z).trans,(dst.base_l Z).closed,fn0_function_l k good.2.1,
    fn0_function_l k fn,good.1,fy,fun _ cl su _ => env.down C dst good.2.2.1 cl su⟩

theoremₛ Guard.no_cover (good : Guard (M := M) P μ s X Y dst.G β R)
    (fy : M.mem F Y) (fn : Fn0_d X X F) (high : OnClosed (M := M) P μ s X R F) :
    ¬ PlainFill (M := M) X F s β := by
  intro fill
  have site := env.site
  have frame := good.frame C env dst fy fn
  haveₛ⟨ν,cf,wn⟩ := env.cofinality
  haveₛ⟨d,X₀,U₀,V,ux,it,bd⟩ := env.run
  haveₛ⟨A,Q,board,no⟩ := env.missed
  have cx := frame.trans _ env.top _ (site.sm _ site.cs)
  haveₛ⟨p,i,D,H,anchors,data,stable,oi,ic,short,read⟩ :=
    frame.minimal C site env.below ux it dst.step bd (fill.upper C frame.closed cx env.succ)
      (fun _ empty hit => good.2.2.2.2
        (frame.zero C site env.below cf wn ux it dst.step bd empty hit))
  have ob := site.cut.1.1
  apply no H short
  intro ξ xb acc B xo
  haveₛ⟨l,li,U,u,seg⟩ := (read ξ).mp (short.1.1.2 _ xb acc)
  haveₛ⟨K,hi,lo⟩ := u
  have cx : M.mem χ ξ := (seg _).mpr ⟨site.cb,lo.1 _ site.cs⟩
  obtain ⟨bu,mu⟩ := anchors U lo.2.2.2.1.2.1 (lo.2.2.1 _ hi.2.1)
  haveₛ⟨N,B',b,j,col⟩ := site.draw C dst (good.2.2.1 U lo.2.2.2.1) lo.1 mu stable.1 lo.2.1
  obtainₛ S,cut := ⟪x ∈ H | x ∈ ξ⟫
  have row : WindowRow (M := M) X R F s D p β l ξ := ⟨U,⟨K,hi,lo⟩,seg⟩
  have proj := (stable.trace C data (oi.transitive _ li) (oi.mem li)
    (ob.transitive _ xb)).mp (row.trace Z oi li read cut)
  exact ⟨S,col.register_program C site frame good.2.2.2.1 high stable.1 ⟨K,hi,lo⟩ bu
    (oi.mem li) (ic _ li) (ob.mem xb) seg ((board.2 _ _ xo).2.2 cx) proj,cut⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
