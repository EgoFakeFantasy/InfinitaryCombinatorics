import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerBound

/-! # A first new subset generates a cover over the fixed small seed

The relation may live on an ordinal above χ. Pack a local injection
into the parameter instead of enlarging the seed in the list codes.
谓词的支撑序数可以超过 χ。把局部单射打进参数，所有列表仍用同一个小初段。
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

theoremₛ power_cover (hw : M.IsOmega w) (wc : M.mem w χ)
    (lim : M.IsLimitOrdinal β) (cb : M.mem χ β)
    (ib : M.mem i β) (rel : M.IsSetRelationOn I A i) (succ : M.SuccessorOf s χ)
    (cut : Ra_first_power_d A β V χ a X Y)
    (num : Ra_local_size_d χ β X) : GradedCover k w X A s β := by
  have oa := cut.ordinal
  have lx := cut.level
  have cl := ja_value_closed_l K₀ oa lx
  have tx := ja_value_trans_l K₀ lx
  have bx : M.MemberSubset β X := fun x h => ja_value_ordinals_l K₀ oa lx _ (cut.above _ h)
  have ax := cl.relation_l k (bx _ ib) rel
  have cx := bx _ cb
  haveₛ⟨c,R,hs⟩ := spred_exists_l I Z ⟨χ,cx⟩ (tx _ ax)
  haveₛ⟨g,L,og,ord⟩ := ja_order_rep_l Z oa lx
  have well := (ra_order_coherence_l K₀ og ord).2.1
  haveₛ⟨W,wy,wc',new⟩ := cut.fresh
  have defW := ra_def_of_step_l Z hw oa lx cut.step hs wy wc' (tx _ cx)
  haveₛ⟨n,G,H,grade,test⟩ := defW.test_l Z hw oa lx cl well hs (tx _ cx)
  have both : ∃ t, M.mem t β ∧ M.mem χ t ∧ M.MemberSubset i t := by
    haveₛ⟨t,tb,ct⟩ := lim.2.2 χ cb
    rcases lim.1.compare_eq_l Z.1 ib tb with eq | it | ti
    · exact ⟨t,tb,ct,fun _ h => eq ▸ h⟩
    · exact ⟨t,tb,ct,(lim.1.mem tb).transitive i it⟩
    exact ⟨i,ib,(lim.1.mem ib).transitive t ti _ ct,fun _ h => h⟩
  haveₛ⟨t,tb,ct,it⟩ := both
  have ot := lim.1.mem tb
  haveₛ⟨q,hull⟩ := test.generated_l Z hw oa lx og ord hs grade ot
    (ot.transitive _ (ot.transitive χ ct w wc)) (tx _ (bx _ tb)) it rel ax ct new
  haveₛ⟨f,fx,inj⟩ := num _ tb
  haveₛ⟨p,px,tag⟩ := cl.1.pair_l k ax hull.2.2.1
  haveₛ⟨u,ux,pair⟩ := cl.1.pair_l k px fx
  refine ⟨g,L,n,og,ord,G,H,grade,u,ux,?_⟩
  intro U closed su uu
  obtain ⟨pu,fu⟩ := closed.2.1.unpair_l k uu pair
  obtain ⟨au,qu⟩ := closed.2.1.unpair_l k pu tag
  have tu := numbered_down C closed.2.1
    (show M.MemberSubset χ U from fun x h => su x ((succ x).mpr (.inl h)))
    fu ((co_inj0_iff_l k).mp inj)
  exact fun x h => hull.2.2.2.2 U tu au qu closed _ (bx x h)

end InfinitaryCombinatorics.DoddJensen.Guessing
