import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Compression

/-! # A single countable set of seeds for all unavoidable low outputs

Use the ambient iteration only to implement each support shift. The
same block works for every output below the root and neither its range
nor the enumeration is required to belong to the Jensen level.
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

variable {U₀ X₀ P g : M.Domain}

theoremₛ countable_seeds (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (data : WindowData k X G F s μ p l) (xt : M.mem X T) (gt : M.mem G T)
    (ft : M.mem F T) (pt : M.mem p T) (sd : M.MemberSubset s d)
    (ld : M.MemberSubset l d) (bd : M.MemberSubset β d) (bm : M.MemberSubset β μ) :
    ∃ D K, M.MemberSubset D μ ∧ M.CardinalLessOrEqual I D w ∧
      WindowHull (M := M) X G F s D p l K ∧
      ∀ x, M.mem x β → Unavoidable (M := M) X G F s μ p l x → M.mem x K := by
  obtain ⟨run⟩ := it.run_l Z
  have st := run.stage_l Z
  have ct := (st.level.closed_l K₀).1
  haveₛ⟨z,zt,tag⟩ := pack_window Z ct xt gt ft pt
  have leg := (run.leg_l Z).base_l Z ux
  obtainₛ P,ran := ⟪ranₛ(run.f)⟫ via (leg.1.inject_l Z).1
  haveₛ⟨δ,dm,fixed⟩ := run.threshold_l Z hw ux ran zt
  haveₛ⟨i,B,im,di,lim,small,part⟩ := oc_shift_block_l I Z hw wm reg dm
  have sub : M.MemberSubset B μ := fun _ h => reg.isCardinal.1.transitive _ im _ (((part _).mp h).1)
  haveₛ⟨K,D,code,kd⟩ := column_exists Z data run.column sub
  have ds := code.size_l I Z (fn0_function_l k run.column) sub (hw.isOrdinal k) small
  have dx : M.MemberSubset D μ := by
    intro y yd
    haveₛ⟨_,_,ay⟩ := (code _).mp yd
    exact (run.column.bound_l ay).2
  refine ⟨D,K,dx,ds,kd,?_⟩
  obtainₛ A,tail := ⟪a ∈ μ | a ∉ δ⟫
  haveₛ⟨E,ce,r⟩ := run.tail_club_l Z dm
  have cols : Ev_image_d I run.N A E := by
    intro y
    rw [r y]
    exact exists_congr fun a => ⟨fun h => ⟨(tail a).mpr ⟨(run.column.bound_l h.2).1,h.1⟩,h.2⟩,
      fun h => ⟨((tail a).mp h.1).2,h.2⟩⟩
  haveₛ⟨H,h⟩ := (data.restrictSeeds Z ce.1.1).window Z (fun _ e => e : M.MemberSubset l l)
  intro x xb force
  refine compress_column Z data run.column hw reg im di lim tail part ?_
    ⟨E,cols,h⟩ ⟨D,code,kd⟩ (force E ce H h)
  intro a b f da gap
  haveₛ⟨g,act⟩ := run.history.seed_shift_l Z run.empty run.root run.tip run.leg ux
    run.length reg run.res ran gap
  have base := act.base_l Z st leg.2.1
  have m : Ra_delta_map_d k T T g := ⟨base.inject_l Z,fun {_ _} => base.delta_l Z⟩
  have low y (yd : M.mem y d) := act.2.2.1 y ((ran y).mpr ⟨y,leg.2.2.2 y yd⟩)
  haveₛ⟨j,map,maps⟩ := fixed_window C data m base.trans ct tag (fixed da gap act)
    (fun _ h => low _ (sd _ h)) (fun _ h => low _ (ld _ h))
  exact ⟨j,map,maps _ (bm _ xb) _ (low _ (bd _ xb)),
    fun a b y z ab ay bz => maps _ (run.column.bound_l ay).2 _ (act.2.2.2 a b y z ab ay bz)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
