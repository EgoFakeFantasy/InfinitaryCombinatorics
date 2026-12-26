import InfinitaryCombinatorics.InnerModel.Lists.InteriorEnumeration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseOrdinary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateEvaluationImage

/-! # Regular cuts below the critical point

Only values with both arguments strictly below the cut need to be
fixed. No continuity or well-foundedness of the ambient model is used.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {w χ μ r F s d a β Y X U V j J R H : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ RegularCut.pull (cut : RegularCut (M := M) Y β)
    (map : Ra_delta_map_d k X Y j) (low : ∀ z, M.mem z β → Rd_entry_d z z j) :
    RegularCut (M := M) X β := by
  refine ⟨cut.1,?_⟩
  intro i ib q qx single
  haveₛ⟨p,py,qp⟩ := map.inject.1.2.2 q qx
  have one := map.unival_l k qp (ra_unival_iff_l.mpr fun {x y z} u v => Z.1.eq_of_same_members y z (single x y z u v))
  haveₛ⟨v,vb,bd⟩ := cut.2 i ib p py (fun _ _ _ h e _ => by rw [ra_unival_iff_l.mp one h e])
  refine ⟨v,vb,?_⟩
  intro x xi y yb xy
  have xx := low x (cut.1.1.transitive _ ib _ xi)
  have yy := low y yb
  apply bd x xi y yb
  transferₛ from xy via map.delta using [xx,yy,qp,rd_entry0_delta_l] reading rd_entry0_sat_l

theoremₛ RegularCut.ground (cut : RegularCut (M := M) Y β)
    (it : Dj_iterable_d k d X U) (ux : M.MemberSubset U X)
    (run : Dj_iterate_d k d X U μ μ Y V) (bd : M.MemberSubset β d) :
    RegularCut (M := M) X β := by
  haveₛ⟨_,g,⟨_,_,_,_,sx,sy,h⟩,fix⟩ := run.fixed_embedding_l Z ux
  have m := h.s0_l I
  haveₛ⟨_,_,lx⟩ := (it.stage_l Z).level
  haveₛ⟨_,_,ly⟩ := run.stage_l.level
  have tx := ja_value_trans_l K₀ lx
  have ty := ja_value_trans_l K₀ ly
  exact cut.pull Z ⟨m.inject,fun {_ _} => m.base_l I k sx sy tx ty⟩ (fun z zb => fix z (bd z zb))

theoremₛ EarlySubsets.ground {A : M.Domain} (early : EarlySubsets I A β Y)
    (it : Dj_iterable_d k d X U) (run : Dj_iterate_d k d X U μ μ Y V)
    (bd : M.MemberSubset β d) : EarlySubsets I A β X := by
  intro v vb x xx xv
  haveₛ⟨D,rank⟩ := ZF.v_exists_l I Z (it.stage_l Z).ordinal
  have low := v_subset_mem_l I rank (ZF.v_ordinal_mem_l I Z rank (bd v vb)) xv
  exact early v vb x ((run.low_rank_l Z (.inr rfl) rank x low).mp xx) xv

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ LowerRows.local_size (lo : LowerRows (M := M) χ μ J R F β a)
    (rows : RegionCharts k χ μ H J R) (it : Dj_iterable_d k d X U)
    (run : Dj_iterate_d k d X U μ μ Y V) (oa : M.IsOrdinal a) (ly : Ja_value_d F a Y)
    (lim : M.IsLimitOrdinal β) (cb : M.mem χ β) (bd : M.MemberSubset β d) :
    Ra_local_size_d χ β X := by
  intro i ib
  haveₛ⟨b,bb,hb,hi⟩ := common_above C lim cb ib
  haveₛ⟨u,ua,L,ll,_,_,⟨f,fl,bf⟩,_⟩ := lo b bb hb
  have fy := ja_value_mono_l K₀ (oa.transitive _ ua) ll ly f fl
  have inj := rows.2.2.1 b f bf
  have num : Numbers I χ b f := .inl inj
  have st := it.stage_l Z
  haveₛ⟨D,rank⟩ := ZF.v_exists_l I Z st.ordinal
  have vb := ZF.v_ordinal_mem_l I Z rank (bd b bb)
  obtainₛ Q, sq := ⟪b ×ₖ b⟫
  have ob := lim.1.mem bb
  have vf := v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank st.limit_l vb vb sq)
    (num.graph Z (ob.transitive _ hb) sq)
  have fx := (run.low_rank_l Z (.inr rfl) rank f vf).mpr fy
  haveₛ⟨α,o,lx⟩ := st.level
  have low z (zb : M.mem z β) := ja_value_trans_l K₀ lx _ st.index z (bd z zb)
  haveₛ⟨g,gx,hg⟩ := ja_restrict_injection_l Z o lx fx (low _ ib) (low _ cb) inj (ob.transitive _ hi)
  exact ⟨g,gx,(co_inj0_iff_l k).mpr hg⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
