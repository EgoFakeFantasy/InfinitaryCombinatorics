import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerGenerate

/-! # Small windows over a bounded relation

The lower hull already contains every ordinal below χ. Consequently any
club of χ gives exactly the same hull, with no iteration or displacement.
下壳已包含 χ 以下全部序数，因此在 χ 上换任意闭无界集都不改变下壳。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


structure PowerSite (k : M.Models KP) (w χ β s i A X : M.Domain) : Prop where
  omega : M.IsOmega w
  wc : M.mem w χ
  limit : M.IsLimitOrdinal χ
  cb : M.mem χ β
  succ : M.SuccessorOf s χ
  ordinal : M.IsOrdinal s
  ib : M.mem i β
  rel : M.IsSetRelationOn (kp_pair_l k) A i
  level : Ra_level_d A X
  bx : M.MemberSubset β X
  num : Ra_local_size_d χ β X
  regular : RegularCut (M := M) X β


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

theoremₛ PowerSite.trans : M.TransitiveSet X := by
  haveₛ⟨_,_,lx⟩ := site.level
  exact ja_value_trans_l K₀ lx

theoremₛ PowerSite.closed : Ra_closed_d A X := by
  haveₛ⟨_,oa,lx⟩ := site.level
  exact ja_value_closed_l K₀ oa lx

theoremₛ PowerSite.ax : M.mem A X :=
  (site.closed C).relation_l k (site.bx _ site.ib) site.rel

theoremₛ PowerSite.traced : Ra_cut_d A X A :=
  ⟨fun x h => ⟨site.trans C _ (site.ax C) x h,h⟩,fun _ _ h => h⟩

theoremₛ PowerSite.small : M.MemberSubset s X := by
  intro x xs
  have cx := site.bx _ site.cb
  exact ((site.succ x).mp xs).elim (site.trans C _ cx _) (fun e =>
    (Z.1.eq_of_same_members _ _ e).symm ▸ cx)

theoremₛ PowerSite.low : M.MemberSubset χ s :=
  fun x h => (site.succ x).mpr (.inl h)

theoremₛ PowerSite.base : M.MemberSubset χ X :=
  site.trans C χ (site.bx χ site.cb)

theoremₛ PowerSite.data
    (fg : M.IsSetFunctionFromTo I G X X) (ff : M.IsSetFunctionFromTo I F X X)
    (px : M.mem p X) (lc : M.MemberSubset l χ) : WindowData k X G F s χ p l :=
  ⟨(site.closed C).1,fg,ff,site.small C,site.base C,px,fun _ h => site.base C _ (lc _ h)⟩

omit site C in
theoremₛ fixed_seed (lim : M.IsLimitOrdinal χ) (sub : M.MemberSubset χ s) :
    StableTail (M := M) X G F s p l χ β χ := by
  have club : Oc_club_d χ χ :=
    ⟨⟨fun _ h => h,fun _ h _ => h⟩,fun x h => lim.2.2 x h⟩
  refine ⟨club,?_⟩
  intro t _ H u x _
  refine ⟨fun h D _ K v => ?_,fun e => e χ club H u⟩
  haveₛ⟨U,hi,lo⟩ := u
  haveₛ⟨V,hv,lv⟩ := v
  exact lo.2.2.2.2 K lv.1 (fun _ z => lv.1 _ (sub _ z))
    (fun _ z => lv.2.2.1 _ (high_mono hi hv (fun _ e => e) hv.2.1 _ z)) lv.2.2.2.1 _ h

end InfinitaryCombinatorics.DoddJensen.Guessing
