import InfinitaryCombinatorics.InnerModel.Lists.Displacement

/-! # Shifting any critical point in the terminal comparison level

Two actual tails are compared at their common endpoint. The resulting
map fixes the whole image of the earlier tail, which contains every
ordinal below its critical point.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {d X U α L Q G N V μ Y W c R : M.Domain}

section
variable (h : Dj_history_d k d X U α L Q G N V)
  (ux : M.MemberSubset U X) (suc : M.SuccessorOf α μ)
  (top : Dj_at_d Q N V μ μ Y W c R) (reg : M.IsRegularCardinal I μ)
include h ux suc top reg

theoremₛ move_critical {i l a b : M.Domain} (il : M.mem i l) (lm : M.mem l μ)
    (ia : Rd_entry_d i a N) (lb : Rd_entry_d l b N) :
    ∃ j, Displacement k Y a b j := by
  have ma := suc.predecessor_mem
  have lt := h.diagram.order.ordinal.transitive μ ma
  have im := reg.isCardinal.1.transitive l lm i il
  obtain_dep ⟨a',P,A,u,E,si⟩ := h.at_l (lt i im)
  obtain_dep ⟨b',B,T,v,F,sl⟩ := h.at_l (lt l lm)
  obtain rfl := h.index_function.2 i a a' ia si.1
  obtain rfl := h.index_function.2 l b b' lb sl.1
  obtain_dep ⟨p,ip⟩ := h.map_l (lt i im) ma (.inr im)
  obtain_dep ⟨_,r,t,_,left,right,mr,mt,_⟩ := ot_gap_reindex_l I Z reg il lm suc
  obtain_dep ⟨j,base,fix,seeds⟩ := h.copy_tail_l Z ux si sl top il lm left right mr mt ip
  obtainₛ z, zero := ⟪∅[M]⟫
  have zm := reg.isCardinal.1.empty_mem_of_nonempty k ⟨l,lm⟩ zero
  obtain_dep ⟨s,_,zs⟩ := left.inject.1.2.2 z (lt z zm)
  obtain_dep ⟨q,_,zq⟩ := right.inject.1.2.2 z (lt z zm)
  obtain rfl := left.root_l (lt i im) zero zs
  obtain rfl := right.root_l (lt l lm) zero zq
  exact ⟨j,⟨base.inject_l Z,fun {_ _} => base.delta_l Z⟩,
    seeds _ _ _ _ _ zm zs zq ia lb,h.index_lt_l Z il ia lb,
    fun x xa => fix x x (h.fixed_l Z ip ia xa)⟩

/-- A single terminal stage admits the displacements simultaneously
on a club. No choice of one new comparison history per point. -/
theoremₛ critical_club {ω : M.Domain} (hw : M.IsOmega ω) (wm : M.mem ω μ) :
    ∃ E, Oc_club_d μ E ∧ ∀ i l, M.mem i E → M.mem l E → M.mem i l →
      ∃ j, Displacement k Y i l j := by
  obtain_dep ⟨E,ce,fix⟩ := h.fixed_club_l Z hw wm reg top.1
  exact ⟨E,ce,fun i l ie le il =>
    move_critical Z h ux suc top reg il (ce.1.1 l le) (fix i ie) (fix l le)⟩

end

theoremₛ move_root {ω : M.Domain} (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (ux : M.MemberSubset U X)
    (p : Dj_iterate_d k d X U μ μ Y W) :
    M.IsOrdinal d ∧ M.mem d μ ∧ ∃ e j, Displacement k Y d e j := by
  obtain_dep ⟨α,L,Q,G,N,V,c,R,suc,rec,top⟩ := p
  have h := (dj_history0_iff_l k).mp rec
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨_,_,so⟩ := h.root_at_l ⟨μ,suc.predecessor_mem⟩ zero
  have ma := suc.predecessor_mem
  obtain_dep ⟨e,we⟩ := (h.index_domain ω).mp (h.diagram.order.ordinal.transitive μ ma ω wm)
  have dm := h.index_lt_l Z (reg.isCardinal.1.transitive ω wm z zw) so.1 top.1
  exact ⟨reg.isCardinal.1.mem dm,dm,e,move_critical Z h ux suc top reg zw wm so.1 we⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
