import Formalizations.MeetingMADNegativeInner.OccurrencePool
import NiceNames

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate WordCode_d / wordCode_m (g i n β ξ t) in M using I :=
  ⟪∃ u v, PairCode_d(g,i,n,u) ∧ PairCode_d(g,β,ξ,v) ∧ PairCode_d(g,u,v,t)⟫

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate CodePoint_d / codePoint_m (g w om γ F H b r t) in M using I, K :=
  ⟪∃ i ∈ γ, ∃ n ∈ om, ∃ β ∈ γ, ∃ ξ ∈ w,
    WordCode_d(g,i,n,β,ξ,t) ∧ ∃ z s p, kpair_sat_l(z,i,n) ∧
      check_sat_l(b,z,s) ∧ entry_sat_l(s,p,r) ∧ OccSlot_d(w,F,H,β,ξ,p)⟫

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate DecodeEdge_d / decodeEdge_m (g w om α F H b guess s p) in M using I, K :=
  ⟪∃ i ∈ α, ∃ n ∈ om, ∃ β ∈ α, ∃ ξ ∈ w, ∃ t ∈ guess,
    WordCode_d(g,i,n,β,ξ,t) ∧ ∃ z, kpair_sat_l(z,i,n) ∧
      check_sat_l(b,z,s) ∧ OccSlot_d(w,F,H,β,ξ,p)⟫

variable (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem wordCode_total {γ P g i n β ξ : M.Domain}
    (prod : M.IsCartesianProduct I P γ γ) (fn : M.IsSetInjectionFromTo I g P γ)
    (hi : M.mem i γ) (hn : M.mem n γ) (hβ : M.mem β γ) (hξ : M.mem ξ γ) :
    ∃ t, M.mem t γ ∧ WordCode_d I g i n β ξ t := by
  obtain ⟨u,hu,cu⟩ := pairCode_total C prod fn hi hn
  obtain ⟨v,hv,cv⟩ := pairCode_total C prod fn hβ hξ
  obtain ⟨t,ht,ct⟩ := pairCode_total C prod fn hu hv
  exact ⟨t,ht,u,v,cu,cv,ct⟩

theorem wordCode_injective {γ P g i n β ξ i' n' β' ξ' t : M.Domain}
    (fn : M.IsSetInjectionFromTo I g P γ)
    (h : WordCode_d I g i n β ξ t) (h' : WordCode_d I g i' n' β' ξ' t) :
    i = i' ∧ n = n' ∧ β = β' ∧ ξ = ξ' := by
  obtain ⟨u,v,hu,hv,ht⟩ := h
  obtain ⟨u',v',hu',hv',ht'⟩ := h'
  obtain ⟨rfl,rfl⟩ := pairCode_injective C fn ht ht'
  obtain ⟨rfl,rfl⟩ := pairCode_injective C fn hu hu'
  obtain ⟨rfl,rfl⟩ := pairCode_injective C fn hv hv'
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem wordCode_at_cut {g α i n β ξ t : M.Domain}
    (cut : ∀ x y z, PairCode_d I g x y z → (M.mem z α ↔ M.mem x α ∧ M.mem y α))
    (code : WordCode_d I g i n β ξ t) :
    M.mem t α ↔ M.mem i α ∧ M.mem n α ∧ M.mem β α ∧ M.mem ξ α := by
  obtain ⟨u,v,cu,cv,ct⟩ := code
  rw [cut u v t ct,cut i n u cu,cut β ξ v cv]
  tauto

/-- The entire final simple name gives one actual subset of the iteration
ordinal, encoding ALL dictionary occurrences (not an externally chosen label). -/
theorem codePoint_set (g w om γ F H b r : M.Domain) :
    ∃ T, ∀ t, M.mem t T ↔ M.mem t γ ∧ CodePoint_d I g w om γ F H b r t := by
  let φ : UnarySchema 8 := {code := closedₛ (codePoint_m
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η : Env M 8 := ⟨fun i => [r,b,H,F,γ,om,w,g].get i,fun _ => w⟩
  have read t : φ.denote η t ↔ CodePoint_d I g w om γ F H b r t := by
    simp only [φ,schema_read,codePoint_sat_l I K Z.1]
    rfl
  obtain ⟨T,hT⟩ := ZF.separation_exists_d Z φ η γ
  exact ⟨T,fun t => (hT t).trans (and_congr_right fun _ => read t)⟩

/-- The stage's guessed subset produces one actual prefix name. All its
coefficients come from the literal earlier dictionary history and it uses
only the checked index-digit product α×ω. -/
theorem decoded_name {g w om α F H b guess B W : M.Domain}
    (base : M.mem b B) (prodW : M.IsCartesianProduct I W α om) :
    ∃ r, Name_d M B r ∧
      (∀ s p, Entry_d M s p r ↔ M.mem p B ∧ DecodeEdge_d I g w om α F H b guess s p) ∧
      (∀ s p, Entry_d M s p r → ∃ z, M.mem z W ∧ Check_d M b z s) := by
  obtain ⟨S,hS,names⟩ := check_image_l Z base W
  let φ : BinarySchema 8 := {code := closedₛ (decodeEdge_m
    (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η : Env M 8 := ⟨fun i => [guess,b,H,F,α,om,w,g].get i,fun _ => w⟩
  have read s p : φ.denote η s p ↔ DecodeEdge_d I g w om α F H b guess s p := by
    simp only [φ,schema_read,decodeEdge_sat_l I K Z.1]
    rfl
  obtain ⟨r,nr,_,gr⟩ := name_comp_l M Z φ η B S names
  have check (s p : M.Domain) (h : DecodeEdge_d I g w om α F H b guess s p) :
      M.mem s S := by
    obtain ⟨i,hi,n,hn,β,hβ,ξ,hξ,t,ht,code,z,pair,cs,occ⟩ := h
    exact (hS s).mpr ⟨z,(prodW z).mpr ⟨i,hi,n,hn,pair⟩,cs⟩
  refine ⟨r,nr,fun s p => ?_,fun s p hp => (hS s).mp ((gr s p).mp hp).1⟩
  exact ⟨fun h => let h' := (gr s p).mp h; ⟨h'.2.1,(read s p).mp h'.2.2⟩,
    fun ⟨hp,h⟩ => (gr s p).mpr ⟨check s p h,hp,(read s p).mpr h⟩⟩

end

end Formalizations.MeetingMADNegativeInner

