import InfinitaryCombinatorics.InnerModel.Lists.PredicatePower
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute

/-! # The relative rank section with a full internal ZFC certificate

A parameter T is present as an element, not merely as a subset.
All heights are computed in the original model. The membership code
and the certificates of separation and collection are transported
along the inclusion of J[A]. They apply to all internal programs.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal

section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate CertifiedRank / certifiedRank_m (w μ A V B) in M using p,I,p.1 :=
  ⟪Ja_member_d(A,B) ∧ (∀ x, x ∈ B ↔ Ja_member_d(A,x) ∧ x ∈ V) ∧
    Formula.satisfies_isTransitive_iff(B) ∧
    (∀ x, KP.ord0_sat_l(x) → (x ∈ B ↔ x ∈ μ)) ∧
    ∃ c R, Smem_d(c,B,R) ∧ zc_model_sat_l(w,c,B,R)⟫

set_predicate CapturesSmall / capturesSmall_m (w χ μ) in M using p,I,p.1 :=
  ⟪∀ V, V_d(μ,V) → ∀ T, Formula.satisfies_isTransitive_iff(T) →
      Formula.satisfies_cardinalLessOrEqual_iff(T,χ) →
    ∃ i ∈ μ, ∃ A B, BinaryOn(A,i) ∧ T ∈ B ∧ CertifiedRank(w,μ,A,V,B)⟫

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ A V B : M.Domain}

theoremₛ CertifiedRank.models (h : CertifiedRank k w μ A V B) (hw : M.IsOmega w)
    (ne : Nonempty {x // M.mem x B}) : (rt_model_l B ne).Models ZFC := by
  obtain_dep ⟨_,_,_,_,_,_,model,cert⟩ := h
  exact cert.membership_l I Z hw model ne

theoremₛ certified_rank (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (rank : V_d I μ V) (strong : PredicateStrong k A μ) :
    ∃ B, CertifiedRank k w μ A V B := by
  let N := ja_model_l Z A
  let W := ja_model_zf_l Z A
  let l := ZF.modelsKP W
  let J := kp_pair_l l
  let e := (Subtype.val : N.Domain → M.Domain)
  have j := (ja_class_l Z A).inner_l
  let t : N.Domain := ⟨μ,ja_member_ordinal_l Z A reg.isCardinal.1⟩
  have rt := predicate_regular Z A (μ := t) reg
  have st := (predicateStrong_iff Z A (μ := t) reg.isCardinal).mp strong
  obtainₛ o,ho := ⟪ωₛ[N]⟫ via W
  have eq : o.val = w := KP.kp_omega_image_eq_l l k e j.inj j.full ho hw
  have ot : N.mem o t := show M.mem o.val μ from eq.symm ▸ wm
  obtain_dep ⟨X,rx⟩ := ZF.v_exists_l J W rt.isCardinal.1
  obtain_dep ⟨c,R,sm,cert⟩ := zc_inaccessible_l (ja_model_zfc_l Z A) ho ot rt st rx
  have read (x : N.Domain) : N.mem x X ↔ M.mem x.val V :=
    rk_image_mem_l W Z e j.inj j.full rx rank x
  refine ⟨X.val,X.property,?_,image_transitive_l e j.full (v_transitive_l J rx),?_,
    c.val,R.val,image_smem_l e j.inj j.full l k sm,?_⟩
  · intro x
    constructor
    · intro m
      have mem := X.property.transitive_l Z m
      exact ⟨mem,(read ⟨x,mem⟩).mp m⟩
    rintro ⟨mem,xv⟩
    exact (read ⟨x,mem⟩).mpr xv
  · intro x ox
    let y : N.Domain := ⟨x,ja_member_ordinal_l Z A ox⟩
    exact (read y).trans ⟨ZF.v_ordinal_height_l Z rank ox, ZF.v_ordinal_mem_l I Z rank⟩
  exact eq ▸ image_zc_model_l e j.inj j.full W Z ho (show M.IsOmega o.val from eq.symm ▸ hw) cert

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {w χ μ : M.Domain}

/-- Mostowski recovery of a single bounded predicate suffices for the
entire transitive parameter. No enumeration external to the model is used. -/
theoremₛ capture_small (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (next : M.IsHartogsNumber I μ χ)
    (all : BoundedStrong k μ) : CapturesSmall k w χ μ := by
  intro V rank T tr size
  obtain_dep ⟨i,ci,f,bj⟩ := ZFC.cardinal_rep_l I C T
  obtain_dep ⟨_,tc⟩ := size
  have im := (next.2 i ci.1).mpr (ZF.exists_compositionInjection Z I bj.1 tc)
  obtain_dep ⟨A,rel,code⟩ := wc_pullback_l Z tr bj
  obtain_dep ⟨B,cert⟩ := certified_rank Z hw wm reg rank (all i im A rel)
  let N := ja_model_l Z A
  let W := ja_model_zf_l Z A
  let e := (Subtype.val : N.Domain → M.Domain)
  have j := (ja_class_l Z A).inner_l
  obtain_dep ⟨z,eq⟩ := wc_recover_l W Z e j.inj j.full
    (a := ⟨i,ja_member_ordinal_l Z A ci.1⟩) (R := ⟨A,ja_relation_self_l Z ci.1 rel⟩) code
  obtain_dep ⟨g,inv⟩ := (show M.Equinumerous I i T from ⟨f,bj⟩).symm Z I
  have tv := ZF.rk_transitive_mem_l I Z tr reg.isCardinal im ⟨g,inv.1⟩ rank
  exact ⟨i,im,A,B,rel,(cert.2.1 T).mpr ⟨eq ▸ z.property,tv⟩,cert⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
