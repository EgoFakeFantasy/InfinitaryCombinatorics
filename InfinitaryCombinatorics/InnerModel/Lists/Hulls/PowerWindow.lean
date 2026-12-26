import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerSite

/-! # The least successful window over the bounded predicate

Pack the support and, whenever present, the cut ordinal into the parameter.
Zero input would compress the upper hull to a single parameter for the
lower operation. The resulting contradiction works at all uncountable cofinalities.
把支撑与可用的截点放进参数。零输入若已足够，上壳可压成下层的单个参数。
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

variable (fg : M.IsSetFunctionFromTo I G X X) (ff : M.IsSetFunctionFromTo I F X X)
  (down : ∀ U, Ra_tclosed_d X G U → M.MemberSubset s U →
    ∀ y, M.mem y β → M.mem y U → M.MemberSubset y U)
  (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
include fg ff down cf wn

theoremₛ PowerSite.zero (empty : ∀ z, ¬ M.mem z l)
    (hit : Fills (M := M) X G F s χ β l) : PlainFill (M := M) X G s β := by
  haveₛ⟨p,px,K,⟨U,u,h⟩,bk⟩ := hit
  have tx := site.trans C
  have cl := (site.closed C).1
  have wx := tx _ (site.base C w site.wc)
  have su := countable_hull C site.omega wx tx cl ff empty u
  refine one_parameter C site.omega cf wn px (ra_tclosed_self_l k cl fg) (site.small C)
    u.2.2.2.1.1 su down ?_
  intro W closed sw uw
  exact fun x xb => h.2.2.2.2 W sw (fun _ e => sw _ (site.low C _ e)) uw closed x (bk x xb)

theoremₛ PowerSite.window (hit : PlainFill (M := M) X F s β)
    (miss : ¬ PlainFill (M := M) X G s β) :
    ∃ p l Y, M.mem p X ∧ (∀ K, Rd_closed_d K → M.mem p K → M.mem i K ∧ M.mem A K ∧
        (M.mem β X → M.mem β K)) ∧ M.IsOrdinal l ∧ M.MemberSubset l χ ∧
      ShortClub I χ β Y ∧ ∀ y, M.mem y Y ↔ ∃ j, M.mem j l ∧
        WindowRow (M := M) X G F s χ p β j y := by
  have sx := site.small C
  have cx := site.base C
  have cl := (site.closed C).1
  haveₛ⟨q,qx,full⟩ := (hit.upper C cl (site.bx _ site.cb) site.succ :
    UniformFill (M := M) X G F s χ β χ)
  haveₛ⟨U,u⟩ := window_exists Z cl fg ff sx cx qx cx
  have st : StableTail (M := M) X G F s q χ χ β χ :=
    fixed_seed site.limit (site.low C)
  have start : Fills (M := M) X G F s χ β χ :=
    ⟨q,qx,U,u,fun _ h => full _ h χ st.1 U u⟩
  haveₛ⟨l,lc,lim,⟨v,vx,H,h,bh⟩,prior⟩ := least_window Z cl fg ff sx cx site.limit.1 cx start
    (fun _ empty fill => miss (site.zero C fg ff down cf wn empty fill))
  have anchor : ∃ b, M.mem b X ∧ (M.mem β X → b = β) := by
    by_cases bx : M.mem β X
    · exact ⟨β,bx,fun _ => rfl⟩
    exact ⟨χ,site.bx _ site.cb,fun t => (bx t).elim⟩
  haveₛ⟨b,bx,eq⟩ := anchor
  haveₛ⟨a,ax,tag⟩ := cl.pair_l k (site.bx _ site.ib) (site.ax C)
  haveₛ⟨o,ox,mark⟩ := cl.pair_l k ax bx
  haveₛ⟨p,px,pair⟩ := cl.pair_l k vx ox
  have lx : M.MemberSubset l X := fun _ t => cx _ (lc _ t)
  haveₛ⟨K,window⟩ := window_exists Z cl fg ff sx cx px lx
  have bk : M.MemberSubset β K := by
    haveₛ⟨V,hi,lo⟩ := window
    haveₛ⟨W,w',low⟩ := h
    have vh := (hi.2.2.2.1.2.1.unpair_l k hi.2.1 pair).1
    have sub := high_mono w' hi (fun _ t => t) vh
    exact fun x xb => low.mono lo sub x (bh x xb)
  haveₛ⟨Y,short,read⟩ := window_club Z cl fg ff sx cx px lx lim site.regular.1.1 lc
    prior window bk (by
      rintro _ _ B ⟨_,_,lo⟩
      exact down B lo.2.2.2.1 lo.1)
  refine ⟨p,l,Y,px,?_,lim.1,lc,short,read⟩
  intro B closed pb
  obtain ⟨ab,bb⟩ := closed.unpair_l k (closed.unpair_l k pb pair).2 mark
  obtain ⟨ib,ub⟩ := closed.unpair_l k ab tag
  exact ⟨ib,ub,fun h => eq h ▸ bb⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
