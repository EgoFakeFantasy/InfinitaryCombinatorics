import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinShort

/-! # The image of a generated mouse covers the ordinals below the cut

Use one target parameter to store the image of the root parameter and a
numbering of the old generator. Pull each closed set back along the actual
iteration leg. No generation of the whole iterate is required.
把根参数的像与旧生成序数的编号合成一个参数，沿实际迭代嵌入回拉闭集。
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

include C in
theoremₛ generated_image (hw : M.IsOmega w)
    (mouse : Dj_mouse1_d k w d X U) (gen : Dj_gen1_d k w d X U r p)
    (run : Dj_iterate_d k d X U μ μ Y V) (bd : M.MemberSubset β d)
    (ob : M.IsOrdinal β) (rb : M.mem r β)
    (num : Ra_local_size_d χ β Y) (succ : M.SuccessorOf s χ)
    (ord : Ra_ordered_d V Y L) (flag : Ra_sw_flag_d k V Y L F) :
    PlainFill (M := M) Y F s β := by
  have ux := mouse.2.2.1
  haveₛ⟨_,g,⟨_,_,_,_,sx,sy,emb⟩,fix⟩ := run.fixed_embedding_l Z ux
  have map := emb.s0_l I
  haveₛ⟨a,oa,lx⟩ := (mouse.2.1.stage_l Z).level
  haveₛ⟨b,ob',ly⟩ := ord.level
  haveₛ⟨t,ot,order⟩ := ord.order
  have tx := ja_value_trans_l K₀ lx
  have ty := ord.trans_l Z
  haveₛ⟨q,qy,pq⟩ := map.inject.1.2.2 _ gen.parameter_mem_l
  haveₛ⟨f,fy,inj⟩ := num _ rb
  haveₛ⟨z,zy,tag⟩ := (ord.closed_l Z).1.pair_l k qy fy
  haveₛ⟨A,h,R,D,cut,oh,ox,seed,hull⟩ := gen.2.2.2
  have same : Ra_cut_d U X U := ⟨fun x h => ⟨ux _ h,h⟩,fun _ _ h => h⟩
  obtain rfl := ra_cut_unique_l Z.1 cut same
  haveₛ⟨n,empty,nw⟩ := hw.1.1
  obtainₛ E,space := ⟪w ⟶ X⟫ using I
  haveₛ⟨G,H,grade,_⟩ := ra_grade_exists_l Z hw oa lx oh ox sx space n nw
  have comm := emb.sw_flag_l Z oa lx ob' ly oh ox ot order sx sy (grade.zero_l empty) flag
  refine ⟨z,zy,?_⟩
  intro W cl sw zw
  obtain ⟨qw,fw⟩ := cl.2.1.unpair_l k zw tag
  have low := numbered_down C cl.2.1 (show M.MemberSubset χ W from
    fun x xc => sw _ ((succ x).mpr (.inl xc))) fw ((co_inj0_iff_l k).mp inj)
  obtainₛ K,read := ⟪x ∈ X | ∃ y ∈ W, rd_entry0_sat_l(x,y,g)⟫
  have pre x : M.mem x K ↔ ∃ y, M.mem y W ∧ Rd_entry_d x y g :=
    (read x).trans ⟨And.right,fun h => ⟨h.elim fun _ v => map.inject.1.input_mem_of_pairMember v.2,h⟩⟩
  have closed := cl.preimage_l Z sx sy map tx ty comm (ja_value_closed_l K₀ oa lx).1 flag.1 pre
  have pk := (pre _).mpr ⟨q,qw,pq⟩
  have sk := closed.skolem_l Z hw oa lx oh ox sx grade (closed.2.1.naturals_l Z hw pk)
  have dk : M.MemberSubset D K := by
    intro x xd
    rcases (seed x).mp xd with xr | eq
    · exact (pre x).mpr ⟨x,low _ xr,fix x (bd _ (ob.transitive _ rb _ xr))⟩
    exact eq.symm ▸ pk
  intro x xb
  have xx := fix x (bd _ xb)
  haveₛ⟨y,yw,xy⟩ := (pre x).mp (hull.2.2 K dk sk x (map.inject.1.input_mem_of_pairMember xx))
  exact map.inject.1.1.2 _ _ _ xy xx ▸ yw

end InfinitaryCombinatorics.DoddJensen.Guessing
