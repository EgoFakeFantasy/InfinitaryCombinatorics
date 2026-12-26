import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinComparison
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinBounded
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredLayer

/-! # The pair straddling grade zero

The weak graph is stored one step above its carrier, together with the first
Skolem flag. The cut may equal the ordinal height of the carrier.
在载体的下一层同时保存弱图和第零级标志图，截点可为载体的序数高度。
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
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

structure ThinPair (k : M.Models KP) (w χ β P X A L G F : M.Domain) : Prop where
  level : Ra_level_d P X
  cut : Ra_cut_d P X A
  order : Ra_ordered_d A X L
  weak : ThinGraph (M := M) χ β A X L G
  high : ∃ n H, Num_d 0 n ∧ Ra_grade_d k w A X L n F H

theoremₛ ThinPair.flag (pair : ThinPair k w χ β P X A L G F) : Ra_sw_flag_d k A X L F := by
  haveₛ⟨_,_,empty,g⟩ := pair.high
  exact g.zero_l empty

theoremₛ ThinPair.data (pair : ThinPair k w χ β P X A L G F)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X)
    (px : M.mem p X) (lx : M.MemberSubset l X) : WindowData k X G F s D p l := by
  haveₛ⟨_,_,_,high⟩ := pair.high
  exact ⟨(pair.order.closed_l Z).1,fn0_function_l k pair.weak.function,high.functions_l.1,
    sx,dx,px,lx⟩

variable (hw : M.IsOmega w)
include Z hw

theoremₛ thin_pair (lev : Ra_level_d P X) (cut : Ra_cut_d P X A) (step : Ja_step_d P X T)
    (ob : M.IsOrdinal β) (bx : M.MemberSubset β X) (cb : M.mem χ β)
    (num : Ra_local_size_d χ β X) :
    ∃ L G F, ThinPair k w χ β P X A L G F ∧ M.mem G T ∧ M.mem F T := by
  haveₛ⟨a,oa,lx⟩ := lev
  have la := ja_value_trace_l K₀ oa lx cut
  haveₛ⟨g,L,og,ord⟩ := ja_order_rep_l Z oa la
  have order : Ra_ordered_d A X L := ⟨⟨a,oa,la⟩,g,og,ord⟩
  have tx := order.trans_l Z
  have cx := bx χ cb
  haveₛ⟨c,R,sx⟩ := spred_exists_l I Z ⟨χ,cx⟩ (show M.MemberSubset A X from fun _ h => (cut.1 _ h).1)
  obtainₛ E,space := ⟪w ⟶ X⟫ using I
  haveₛ⟨n,empty,nw⟩ := hw.1.1
  haveₛ⟨F,H,grade,_⟩ := ra_grade_exists_l Z hw oa la og ord sx space n nw
  haveₛ⟨cl,xt,top⟩ := ja_step_spec_l K₀ step
  have loc : Rd_local_d X T := ⟨tx,(order.closed_l Z).1,top,cl.1⟩
  have at' := cl.2 X top A cut
  have lt := ord.mem_l K₀ cl.1 (ja_step_trans_l K₀ tx step) at' top og
  have ly : Rd_enclosed_d T L := by
    refine loc.subset_l k lt ?_
    intro p pl
    have bound := ord.bound_l K₀ og
    balance [loc.inner,rd_opair_value_l,Z.1] via [bound]
  haveₛ⟨t,ot,sc⟩ := KP.ordinal_successor_l k oa
  haveₛ⟨Y,ly'⟩ := ja_value_exists_l K₀ P t
  have lT : Ja_value_d P t T := (ja_step_unique_l K₀ (ja_successor_l K₀ oa sc lx ly') step) ▸ ly'
  have bt := ja_endpoint_l Z ot lT top tx ob bx
  haveₛ⟨G,gt,low⟩ := thin_table Z hw order loc
    (loc.subset_l k at' (fun _ h => (cut.1 _ h).1)) ly
    (loc.subset_l k (xt _ cx) (tx _ cx)) (loc.subset_l k bt bx) num
  haveₛ⟨δ,O,od,ord'⟩ := ja_order_rep_l Z oa lx
  have full : Ra_ordered_d P X O := ⟨⟨a,oa,lx⟩,δ,od,ord'⟩
  have eq := (full.trace_l Z cut).congr_l Z order fun _ _ => Iff.rfl
  subst O
  exact ⟨L,G,F,⟨⟨a,oa,lx⟩,cut,order,low,n,H,empty,grade⟩,gt,
    (grade.step_l Z hw oa lx step at' od ord').1⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
