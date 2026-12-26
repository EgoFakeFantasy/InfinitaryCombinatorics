import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Threshold
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinMap

/-! # Gap shifts at the top level

There is no requirement that the carrier belong to its own iterate. Bound
the supports of the small upper hull and compare the weak operations directly.
在顶层直接移动弱图。只给上壳元素的支撑取共同界，不要求层属于自身。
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
  (pair : ThinPair k w χ β P X V L G F)
  (run : Dj_high_run_m k d X₀ U₀ μ X V)
include C site pair run

theoremₛ ThinPair.control (inf : M.IsInfiniteCardinal I w χ)
    (sb : M.MemberSubset s β) (ux : M.MemberSubset U₀ X₀) (bd : M.MemberSubset β d)
    (lc : M.MemberSubset l χ) (data : WindowData k X G F s μ p l) :
    ∃ c, M.mem c μ ∧ ShiftControl k X G F s p l run.N μ β c := by
  have hw := site.omega
  have reg := site.regular
  have wm := site.wm C
  have oc := site.cut.1.1.mem site.cb
  have cm := site.sm _ site.cs
  have cx := data.small _ site.cs
  have tx := pair.order.trans_l Z
  haveₛ⟨U,hi⟩ := ra_thull_exists_l Z data.closed data.high data.inputs data.param data.param
  have small := hull_size C hw inf (oc.transitive w site.wc) (tx _ cx) tx
    data.closed data.high (fun _ t => .inl (lc _ t)) hi
  have leg := (run.leg_l Z).base_l Z ux
  obtainₛ R,ran := ⟪ranₛ(run.f)⟫ via (leg.1.inject_l Z).1
  haveₛ⟨c,cm',fix⟩ := simultaneous_threshold C hw reg run ux ran cm small hi.2.2.2.1.1
  haveₛ⟨e,em,fixβ⟩ := run.threshold_l Z hw ux ran (data.seeds _ site.bm)
  have om := reg.isCardinal.1
  have both : ∃ z, M.mem z μ ∧ ∀ a, M.mem a μ → M.mem z a → M.mem c a ∧ M.mem e a := by
    rcases om.compare_eq_l Z.1 cm' em with eq | ce | ec
    · subst e; exact ⟨c,cm',fun _ _ ca => ⟨ca,ca⟩⟩
    · exact ⟨e,em,fun _ am ea => ⟨(om.mem am).transitive _ ea _ ce,ea⟩⟩
    exact ⟨c,cm',fun _ am ca => ⟨ca,(om.mem am).transitive _ ca _ ec⟩⟩
  haveₛ⟨z,zm,bound⟩ := both
  refine ⟨z,zm,?_⟩
  intro a b f za gap
  obtain ⟨ca,ea⟩ := bound a (om.transitive b gap.2.1 _ gap.1) za
  haveₛ⟨j,act⟩ := run.history.seed_shift_l Z run.empty run.root run.tip run.leg ux
    run.length reg run.res ran gap
  have emb := (ra_fin_map_iff_l k).mp act.1
  have low y (yb : M.mem y β) := act.2.2.1 y ((ran y).mpr ⟨y,leg.2.2.2 y (bd y yb)⟩)
  have all := fix ca gap act
  have bb := fixβ ea gap act
  have map := pair.windowMap Z hw pair emb (low _ site.cb) (fun _ _ xy => emb.member xy bb)
    (fun _ xs => low _ (sb _ xs)) (fun _ xl => all _ (hi.1 _ xl)) (all _ hi.2.1) (by
      intro W h x xw
      exact ⟨x,all _ (high_mono h hi (fun _ t => t) hi.2.1 _ xw)⟩)
  haveₛ⟨B,cb,fixed⟩ := run.fixed_tail_l C hw wm reg gap act
  exact ⟨j,B,map,low,cb,fixed,act.2.2.2⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
